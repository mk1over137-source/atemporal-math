#!/usr/bin/env python3
"""Run offline regression checks on the extracted v21 archive. No files are written."""
import argparse
from pathlib import Path
import runpy


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=here.parent)
    inv = runpy.run_path(str(here / "inventory.py"))
    kit = inv["Archive"](parser.parse_args().root)
    _, model = inv["sources"](kit)
    inv["evidence"](kit, model)
    lines = kit.read("logs/check.log").splitlines(keepends=True)

    # Alter only in-memory copies of the actual transcript. In particular, the
    # last two replay rows are distinct in the original checked above.
    def reject(label, i, replacement):
        altered = lines.copy()
        altered[i] = replacement
        try:
            inv["transcript"](b"".join(altered), model)
        except ValueError:
            return
        raise AssertionError(f"Accepted {label}")

    def first(prefix):
        return next(i for i, line in enumerate(lines) if line.startswith(prefix))

    compile_at = first(b"Compiled ")
    audit_end = first(b"Axiom audit passed ")
    reject("missing clean build marker", compile_at - 1, b"")
    reject("shortened source digest", compile_at, lines[compile_at][:-2] + b"\n")
    reject("mismatched lint row", compile_at + 1, lines[compile_at + 3])
    reject("missing signature", first(b"Point :"), b"")
    reject("missing public axiom row", first(b"'"), b"")
    reject("duplicate audit row", audit_end - 1, lines[audit_end - 2])
    reject("missing declaration total", audit_end, b"")
    reject("duplicate replay row", -2, lines[-3])
    reject("missing final marker", -1, b"")
    reject("extra final marker", -1, lines[-1] * 2)
    print("Accepted the archived transcript and rejected all ten altered copies.")


if __name__ == "__main__":
    main()
