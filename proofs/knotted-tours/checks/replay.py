"""Run all four checks and compare their output with the saved output."""

import runpy
import sys
from contextlib import redirect_stdout
from difflib import unified_diff
from io import StringIO
from pathlib import Path


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    root = Path(__file__).resolve().parent
    # Isolated mode drops the script directory. Use the sibling polygon module.
    sys.path.insert(0, str(root))
    for name in ("finite_bounds", "polygon", "competing", "orders"):
        saved = root / (name + ".txt")
        expected = saved.read_text(encoding="utf-8")
        output = StringIO()
        with redirect_stdout(output):
            runpy.run_path(str(root / (name + ".py")), run_name="__main__")
        actual = output.getvalue()
        if actual != expected:
            diff = unified_diff(
                expected.splitlines(keepends=True),
                actual.splitlines(keepends=True),
                fromfile=saved.name,
                tofile=name + " (rerun)",
            )
            raise SystemExit("".join(diff))
        print(f"{name}.py matches {saved.name}", flush=True)


if __name__ == "__main__":
    main()
