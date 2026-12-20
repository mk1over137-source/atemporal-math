"""Reproduce and explore the Atemporal Math benchmark."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPERIMENT = ROOT / "experiments" / "riemann"
REPOSITORY = "mk1over137-source/atemporal-math"
ROOTS = {"rh": "riemannHypothesis", "grh": "LFunction_eq_zero_re"}
