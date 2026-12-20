"""Explore the Atemporal Math collection of Cogentic proofs or fetch the original files."""

import argparse
import hashlib
import http.client
import json
import re
import sys
import tarfile
import tempfile
from contextlib import closing
from pathlib import Path
from urllib.parse import urlsplit

from .lean_sources import build_graph

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "sources" / "cogentic"
CACHE = ROOT / ".cache" / "cogentic"
REPOS = {"google-deepmind/superhuman", "google-research/google-research"}


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def validate_file(key, file, revisions):
    """Constrain sources by host, immutable version and relative cache key."""
    if not all(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", s) for s in key.split("/")):
        raise ValueError(f"Unsafe cache key {key!r}")
    if type(file["bytes"]) is not int or not 0 < file["bytes"] <= 64 * 1024**2:
        raise ValueError(f"Invalid byte size for {key}")
    if not re.fullmatch("[a-f0-9]{64}", file["sha256"]):
        raise ValueError(f"Invalid digest for {key}")
    url = file["url"]
    if match := re.fullmatch(r"arxiv/(\d{4}\.\d{5}v[1-9]\d*)\.pdf", key):
        valid = url == "https://arxiv.org/pdf/" + match[1]
    elif match := re.fullmatch(r"packages/[\w-]+-([a-f0-9]{40})\.tar\.gz", key):
        valid = re.fullmatch(
            r"https://codeload\.github\.com/leanprover(?:-community)?/[\w-]+/tar\.gz/" + match[1],
            url,
        )
    else:
        repo = "/".join(key.split("/")[:2])
        valid = repo in REPOS and url == (
            f"https://raw.githubusercontent.com/{repo}/{revisions[repo]}/{key[len(repo) + 1 :]}"
        )
    if not valid:
        raise ValueError(f"Unexpected source URL for {key}")


def graph(key, record):
    formal = record["formal"]
    if formal["status"] != "source" or formal["graph"] != f"graphs/{key}.json":
        raise ValueError(f"No source graph for {key}")
    path = DATA / formal["graph"]
    if digest(path) != formal["graph_sha256"]:
        raise ValueError(f"Graph digest mismatch for {key}")
    return read(path)


def assets(record):
    return set(record["assets"]) | set(record["formal"].get("libraries", []))


def load():
    collection = read(DATA / "collection.json")
    files = read(DATA / "files.json")
    refs = read(DATA / "references.json")
    pins = collection["repositories"]
    if (
        collection["schema"] != 1
        or set(pins) != REPOS
        or not all(re.fullmatch(r"[0-9a-f]{40}", rev) for rev in pins.values())
    ):
        raise ValueError("Invalid collection header")
    for key, file in files.items():
        validate_file(key, file, pins)
    included = {collection["methods"]["pdf"]}
    if refs.keys() != collection["records"].keys():
        raise ValueError("Reference index does not match the collection")
    for key, r in collection["records"].items():
        f = r["formal"]
        if not re.fullmatch("[a-z0-9-]+", key) or f["status"] not in {
            "paper",
            "source",
            "announced",
        }:
            raise ValueError("Invalid result or evidence status")
        if not {r["pdf"], r["attribution"]} <= set(r["assets"]):
            raise ValueError(f"Missing paper or attribution for {key}")
        if key == "sample-compression" and r.get("alternate") not in r["assets"]:
            raise ValueError(f"Missing alternate edition for {key}")
        included.update(assets(r))
        ref = refs[key]
        pages = [e["page"] for e in r["outline"]] + list(ref["bibliography"].values())
        for group in ("labels", "citations"):
            pages.extend(p for hits in ref[group].values() for p in hits)
        if (
            ref["pages"] != r["pages"]
            or not pages
            or not 1 <= min(pages) <= max(pages) <= r["pages"]
        ):
            raise ValueError(f"Invalid PDF page for {key}")
        if not ref["citations"].keys() <= ref["bibliography"].keys():
            raise ValueError(f"Unresolved bibliography key for {key}")
        if f["status"] == "source":
            g = graph(key, r)
            if f["project"] not in r["assets"] and not any(
                a.startswith(f["project"] + "/") for a in r["assets"]
            ):
                raise ValueError(f"Missing formal project for {key}")
            for pin in g["packages"]:
                path = f"packages/{pin['name']}-{pin['rev']}.tar.gz"
                expected = (
                    pin["url"].replace("github.com", "codeload.github.com")
                    + "/tar.gz/"
                    + pin["rev"]
                )
                if path not in f["libraries"] or files[path]["url"] != expected:
                    raise ValueError(f"Unresolved library {pin['name']} in {key}")
    if included != files.keys():
        raise ValueError("Missing or unused files in source ledger")
    return collection, files


def local(key):
    path = CACHE / key
    if path.resolve() != path.absolute() or not path.resolve().is_relative_to(CACHE.resolve()):
        raise ValueError(f"Unsafe cache path {key}")
    return path


def check(path, file):
    if not path.is_file() or path.stat().st_size != file["bytes"] or digest(path) != file["sha256"]:
        raise ValueError(f"Missing or altered file: {path}")


def fetch(key, file, pins):
    validate_file(key, file, pins)
    path = local(key)
    if path.exists():
        check(path, file)
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    u = urlsplit(file["url"])
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        target = Path(tmp) / "download"
        with closing(http.client.HTTPSConnection(u.hostname, timeout=90)) as conn:
            conn.request("GET", u.path, headers={"User-Agent": "atemporal-math/0.1"})
            with conn.getresponse() as response, target.open("xb") as out:
                if response.status != 200:
                    raise ValueError(f"HTTP {response.status} for {key}")
                while block := response.read(1024**2):
                    if out.tell() + len(block) > file["bytes"]:
                        raise ValueError(f"Oversized response for {key}")
                    out.write(block)
        check(target, file)
        path.hardlink_to(target)


def verify_libraries(formal, files):
    """Check the pinned Mathlib manifest, including inherited packages."""
    libs = formal["libraries"]
    (ml,) = (key for key in libs if key.startswith("packages/mathlib-"))
    rev = files[ml]["url"].split("/")[-1]
    with tarfile.open(local(ml)) as tar:
        required = json.load(tar.extractfile(f"mathlib4-{rev}/lake-manifest.json"))["packages"]
    expected = {ml}
    for pkg in required:
        key = f"packages/{pkg['name']}-{pkg['rev']}.tar.gz"
        url = pkg["url"].replace("github.com", "codeload.github.com") + "/tar.gz/" + pkg["rev"]
        if key not in libs or files[key]["url"] != url:
            raise ValueError(f"Mathlib dependency mismatch for {key}")
        expected.add(key)
    if set(libs) != expected:
        raise ValueError("Unexpected package in Mathlib dependency set")


def verify(records, files, complete=False, references=False):
    checked = projects = 0
    for key, file in files.items():
        path = local(key)
        if complete or path.exists():
            check(path, file)
            checked += 1
    if complete:
        for key, r in records.items():
            f = r["formal"]
            if f["status"] != "source":
                continue
            if build_graph(local(f["project"])) != graph(key, r):
                raise ValueError(f"Static source graph mismatch for {key}")
            verify_libraries(f, files)
            projects += 1
    if references:
        from scripts.paper_references import reference_index

        refs = read(DATA / "references.json")
        for key, r in records.items():
            check(local(r["pdf"]), files[r["pdf"]])
            if reference_index(local(r["pdf"])) != refs[key]:
                raise ValueError(f"Check Poppler version and reference index for {key}")
    print(
        f"Ledger OK. Verified {checked}/{len(files)} files. Rebuilt {projects} static Lean graphs."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list")
    sub.add_parser("reader", help="Build an offline HTML guide after fetch all")
    sub.add_parser("show").add_argument("id")
    sub.add_parser("fetch").add_argument("id", help="A result ID, methods or all")
    deps = sub.add_parser("imports")
    deps.add_argument("id")
    deps.add_argument("module", nargs="?")
    v = sub.add_parser("verify")
    v.add_argument(
        "--complete", action="store_true", help="Require all files and recompute static graphs"
    )
    v.add_argument(
        "--references", action="store_true", help="Recompute PDF locators with pdftotext"
    )
    args = parser.parse_args()
    try:
        data, files = load()
        rows = data["records"]
        if args.command == "list":
            for key, r in rows.items():
                print(key, r["formal"]["status"], r["title"], sep="\t")
            print(
                f"All files including methods and dependencies: {sum(f['bytes'] for f in files.values()):,} bytes"
            )
            return
        if args.command == "reader":
            from .proof_reader import render

            verify(rows, files, complete=True)
            graphs = {k: graph(k, r) for k, r in rows.items() if r["formal"]["status"] == "source"}
            output = local("index.html")
            html = render(data, read(DATA / "references.json"), graphs)
            with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
                page = Path(tmp) / "index.html"
                page.write_text(html, encoding="utf-8")
                page.replace(output)
            print(output)
            return
        if args.command == "verify":
            return verify(rows, files, args.complete, args.references)
        if args.command == "fetch":
            if args.id == "all":
                selected = set(files)
            elif args.id == "methods":
                selected = {data["methods"]["pdf"]}
            else:
                selected = assets(rows[args.id])
            for key in sorted(selected):
                fetch(key, files[key], data["repositories"])
                print(local(key))
            return
        r = rows[args.id]
        if args.command == "imports":
            g = graph(args.id, r)
            result = (
                g["modules"][args.module]
                if args.module
                else {k: v for k, v in g.items() if k != "modules"}
            )
        else:
            result = {**r, "download": files[r["pdf"]]["url"]}
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except (ValueError, OSError, KeyError, http.client.HTTPException, tarfile.TarError) as exc:
        sys.exit(f"Cogentic: {exc}")


if __name__ == "__main__":
    main()
