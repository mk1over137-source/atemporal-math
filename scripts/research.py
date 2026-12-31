"""Read published research metadata and verify individual source files offline."""

import argparse
import json
import re
from pathlib import Path

if __package__:
    from . import sources
else:
    import sources

DIRECTORY = sources.MANIFEST.parent / "2026-12-20"
RELEASES = (DIRECTORY / "releases.json", DIRECTORY.parent / "2026-12-29" / "releases.json")


def read(name):
    return json.loads((DIRECTORY / name).read_text(encoding="utf-8"))


def _unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def load_releases(paths=RELEASES):
    """Combine dated supplements, keeping card and project IDs in separate namespaces."""
    cards, papers, projects = {}, {}, {}
    for path in paths:
        release = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_object)
        if release["schema_version"] != 1 or release["as_of"] != path.parent.name:
            raise ValueError(f"Unexpected research schema or date for {path}")
        for kind in ("papers", "methods", "updates"):
            for slug, card in release.get(kind, {}).items():
                if slug in cards:
                    raise ValueError(f"Duplicate research ID {slug!r} in {path}")
                cards[slug] = card
        papers.update(release["papers"])
        for slug, project in release["projects"].items():
            if slug in projects:
                raise ValueError(f"Duplicate project ID {slug!r} in {path}")
            projects[slug] = project
    return cards, papers, projects


def tree_files(group):
    """Yield only reviewed paths in one upstream project directory."""
    prefix = group["subtree"] + "/"
    seen = set()
    for entry in group["files"]:
        name = entry["path"]
        if (
            not name.startswith(prefix)
            or name in seen
            or "\\" in name
            or set(name.split("/")) & {"", ".", ".."}
        ):
            raise ValueError(f"Invalid source path {name!r}")
        seen.add(name)
        if not re.fullmatch("[a-f0-9]{40}", group["revision"]):
            raise ValueError("Missing a pinned source revision")
        url = f"https://raw.githubusercontent.com/{group['repository']}/{group['revision']}/{name}"
        if entry["url"] != url:
            raise ValueError(f"File and source URL disagree for {name}")
        yield name[len(prefix) :], entry


def check_tree(group, folder):
    root = folder.resolve(strict=True)
    count = 0
    for relative, entry in tree_files(group):
        path = root / relative
        if not path.is_relative_to(root) or path.resolve(strict=True) != path:
            raise ValueError(f"Unexpected path or symlink in {relative}")
        sources.check_file(entry, path)
        count += 1
    if not count:
        raise ValueError("Empty file index")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    try:
        cards, papers, projects = load_releases()
        groups = read("files.json")["projects"]
    except (OSError, KeyError, ValueError) as exc:
        parser.error(str(exc))
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("list", help="list paper, method and update IDs")
    show = actions.add_parser("show", help="show the claim, scope, evidence and relevant project")
    show.add_argument("id", choices=cards)
    file = actions.add_parser("verify-paper", help="compare a paper with its recorded digest")
    file.add_argument("id", choices=papers)
    file.add_argument("path", type=Path)
    file.add_argument("--tex", action="store_true", help="check the source file or archive instead")
    tree = actions.add_parser("verify-tree", help="check listed files under a project directory")
    tree.add_argument("id", choices=groups)
    tree.add_argument("directory", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "list":
            for slug, card in cards.items():
                print(f"{slug:24} {card['title']}")
        elif args.action == "show":
            card = cards[args.id]
            result = {"record": card}
            if "project" in card or "source_id" in card:
                records = sources.load()
                source_id = card.get("source_id")
                if "project" in card:
                    project = projects[card["project"]]
                    result["project"] = project
                    result["dependencies"] = [records[k] for k in project["dependency_ids"]]
                    source_id = source_id or project.get("source_id")
                if source_id:
                    result["archive"] = records[source_id]
            print(json.dumps(result, ensure_ascii=False, indent=2))
        elif args.action == "verify-paper":
            fmt = "tex" if args.tex else "pdf"
            if fmt not in cards[args.id]:
                parser.error(f"No {fmt} digest for {args.id}")
            sources.check_file(cards[args.id][fmt], args.path)
            print(f"Verified {args.id} {fmt} bytes and SHA-256")
        else:
            count = check_tree(groups[args.id], args.directory)
            print(f"Verified {count} indexed files for {args.id}")
    except (OSError, KeyError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
