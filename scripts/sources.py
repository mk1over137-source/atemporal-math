"""Explore the public source ledger. Only 'fetch' makes a network request."""

import argparse
import hashlib
import http.client
import json
import re
import tempfile
from contextlib import closing
from datetime import date
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "sources" / "manifest.json"
CACHE = ROOT / ".cache" / "sources"
KINDS = ("archive", "revision", "statement", "paper", "registry")
TREE = re.compile(r"https://github\.com/([\w-]+/[\w.-]+)/tree/([0-9a-f]{40})", re.ASCII)


def archive_url(row):
    match = TREE.fullmatch(row["page"])
    if not match or match[1].endswith(("/.", "/..")):
        raise ValueError(f"{row['id']} needs a full GitHub revision")
    return f"https://codeload.github.com/{match[1]}/tar.gz/{match[2]}"


def load(path=MANIFEST):
    data = json.loads(path.read_text(encoding="utf-8"))
    if data["schema_version"] != 1:
        raise ValueError("Unsupported source schema")
    date.fromisoformat(data["as_of"])
    records = {}
    for row in data["records"]:
        key = row["id"]
        if key in records or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", key):
            raise ValueError(f"Invalid or duplicate source ID {key!r}")
        if row["kind"] not in KINDS or not row["title"].strip() or not row["scope"].strip():
            raise ValueError(f"Invalid description for {key}")
        if row["kind"] == "revision":
            archive_url(row)  # Validate the commit even for reference-only sources.
        else:
            if type(row["bytes"]) is not int or row["bytes"] <= 0:
                raise ValueError(f"Invalid size for {key}")
            if not re.fullmatch(r"[0-9a-f]{64}", row["sha256"]):
                raise ValueError(f"Invalid SHA-256 for {key}")
            if row["kind"] == "archive" and row["url"] != archive_url(row):
                raise ValueError(f"Archive URL must match the repository and commit for {key}")
        for url in (row["page"], row.get("url", row["page"])):
            parts = urlsplit(url)
            if parts.scheme != "https" or not parts.hostname or parts.username is not None:
                raise ValueError(f"Invalid public URL for {key}")
        records[key] = row
    for key, row in records.items():
        for other in row.get("related", []):
            if other not in records:
                raise ValueError(f"Unknown link from {key} to {other}")
    return records


def check_file(row, path):
    if row["kind"] == "revision":
        raise ValueError("This record identifies a commit without a file digest")
    if not path.is_file() or path.stat().st_size != row["bytes"]:
        raise ValueError(f"Missing file or unexpected byte size for {path}")
    with path.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != row["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {path}")


def cache_path(row):
    return CACHE / f"{row['id']}-{row['sha256']}.tar.gz"


def fetch(row):
    """Fetch one validated GitHub archive. Never unpack it or follow redirects."""
    if row["kind"] != "archive" or row["url"] != archive_url(row):
        raise ValueError("Only pinned GitHub archives support fetch")
    target = cache_path(row)
    if target.exists():
        check_file(row, target)
        return target
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as staging:
        tmp = Path(staging) / "download"
        with closing(http.client.HTTPSConnection("codeload.github.com", timeout=60)) as conn:
            conn.request("GET", urlsplit(row["url"]).path)
            with conn.getresponse() as response, tmp.open("xb") as out:
                if response.status != 200:
                    raise ValueError(f"Expected HTTP 200, got {response.status}")
                while block := response.read(1024 * 1024):
                    if out.tell() + len(block) > row["bytes"]:
                        raise ValueError("Download exceeds pinned byte size")
                    out.write(block)
        check_file(row, tmp)
        target.hardlink_to(tmp)  # Atomic publication without replacing an existing file.
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("list", help="list all records and sizes")
    actions.add_parser("show", help="print a source record").add_argument("id")
    actions.add_parser("fetch", help="download one GitHub archive to .cache/sources").add_argument(
        "id"
    )
    verify = actions.add_parser("verify", help="check the ledger and cached files, or one file")
    verify.add_argument("id", nargs="?")
    verify.add_argument("--file", type=Path, help="check a local copy of the selected record")
    args = parser.parse_args()
    try:
        records = load()
        if args.action == "list":
            for key, row in records.items():
                size = f"{row['bytes']:,}" if "bytes" in row else "-"
                print(f"{key:<23} {row['kind']:<10} {size:>13}  {row['title']}")
            return
        if args.action == "verify" and not args.id:
            if args.file:
                parser.error("--file requires an ID")
            checked = 0
            for row in records.values():
                if row["kind"] == "archive" and cache_path(row).exists():
                    check_file(row, cache_path(row))
                    checked += 1
            print(f"Validated {len(records)} records and {checked} cached archives")
            return
        if args.id not in records:
            parser.error(f"unknown ID {args.id!r}, see 'list'")
        row = records[args.id]
        if args.action == "show":
            print(json.dumps(row, indent=2, ensure_ascii=False))
        elif args.action == "fetch":
            print(fetch(row))
        else:
            if not args.file and row["kind"] != "archive":
                parser.error("only archives have a cache path, use --file for other digests")
            check_file(row, args.file or cache_path(row))
            print(f"Verified {args.id} against the pinned size and SHA-256")
    except (OSError, ValueError, TypeError, KeyError, http.client.HTTPException) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
