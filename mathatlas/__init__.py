"""Reproduce and explore the Math Without History benchmark."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPERIMENT = ROOT / "experiments" / "riemann"
REPOSITORY = "mk1over137-source/math-without-history"
ROOTS = {"rh": "riemannHypothesis", "grh": "LFunction_eq_zero_re"}
