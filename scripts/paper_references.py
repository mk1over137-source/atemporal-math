"""Locate printed labels and bracket citations in trusted local manuscripts.

These are page locators, not proof dependencies. A label can be stated, used
or just mentioned. Numbered citations can resemble mathematical notation.
Physical page numbers start at one, including covers and blank pages.
"""

import re
import subprocess
from collections import defaultdict
from pathlib import Path

_NUMBER = r"(?:[A-Z]\.|[1-9][0-9]{0,3}\.)?[0-9]{1,4}(?:\.[0-9]{1,4})*"
_LABEL = re.compile(
    r"\b((?:Theorem|Lemma|Proposition|Definition|Claim|Fact|Conjecture|Remark|"
    r"Algorithm|Section)s?|Corollary|Corollaries)\s+(" + _NUMBER + r")(?!\w)"
)
_MORE = re.compile(r"(?:,\s+(?:and\s+)?|\s+and\s+)(" + _NUMBER + r")(?!\w)")
_HEADING = re.compile(r"(?i)(?:\d+\.?\s+)?(?:references|bibliography)")
_APPENDIX = re.compile(r"(?:Appendix\s+)?[A-Z]\s+[A-Z][a-z]+")
_KEY = r"(?:[1-9][0-9]{0,3}|[A-Z][A-Za-z+]{0,12}[0-9]{2,4}[a-z]?)"
_ENTRY = re.compile(r"\[(" + _KEY + r")\]\s+\S")
# Restrict bracket groups to known bibliography keys. Require spaces after
# commas and an explicit locator for forms such as [22, Theorem 1].
_CITATION = re.compile(
    r"(?<![\w)\]])\[(" + _KEY + r"(?:,\s+" + _KEY + r")*)"
    r"(?:,\s+(?:Theorem|Lemma|Proposition|Corollary|Definition|Section|Chapter|Ch\.|§|p\.)"
    r"[a-z]*\s+[^\[\]]{1,80})?\]"
)


def _ordered(mapping):
    return {key: sorted(values) for key, values in sorted(mapping.items())}


def _index(text):
    pages = text.removesuffix("\f").split("\f")
    if not text.strip():
        raise ValueError("No extractable text")
    bibliography = {}
    body = []
    in_references = False
    for page, content in enumerate(pages, 1):
        lines = []
        for line in content.splitlines():
            line = line.strip()
            if line == str(page):
                continue
            if _HEADING.fullmatch(line):
                in_references = True
            if in_references and _APPENDIX.match(line):
                in_references = False
            if in_references:
                if match := _ENTRY.match(line):
                    bibliography.setdefault(match[1], page)
            else:
                lines.append(line)
        body.append(" ".join(lines))

    labels = defaultdict(set)
    citations = defaultdict(set)
    for page, prose in enumerate(body, 1):
        for citation in _CITATION.finditer(prose):
            keys = re.split(r",\s+", citation[1])
            if all(key in bibliography for key in keys):
                for key in keys:
                    citations[key].add(page)
        # Do not assign a cited paper's theorem number to the current paper.
        prose = _CITATION.sub(" ", prose)
        for match in _LABEL.finditer(prose):
            kind = "Corollary" if match[1] == "Corollaries" else match[1].removesuffix("s")
            labels[f"{kind} {match[2]}"].add(page)
            if match[1].endswith("s"):
                end = match.end()
                while other := _MORE.match(prose, end):
                    labels[f"{kind} {other[1]}"].add(page)
                    end = other.end()
    return {
        "pages": len(pages),
        "labels": _ordered(labels),
        "bibliography": bibliography,
        "citations": _ordered(citations),
    }


def reference_index(path: Path) -> dict:
    """Read one local PDF with Poppler. The result contains no extracted prose."""
    with path.open("rb", buffering=0) as stream:
        if stream.read(5) != b"%PDF-":
            raise ValueError("Expected a PDF")
        stream.seek(0)
        result = subprocess.run(
            ["pdftotext", "-layout", "-enc", "UTF-8", "-", "-"],
            stdin=stream,
            stdout=subprocess.PIPE,
            check=True,
            timeout=120,
        )
    return _index(result.stdout.decode("utf-8"))
