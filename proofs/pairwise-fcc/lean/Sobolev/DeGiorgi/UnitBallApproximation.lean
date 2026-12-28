import Sobolev.DeGiorgi.UnitBallApproximationCore

/- This file is derived from the Lean project DeGiorgi by S. Armstrong and J. Kempe
(Apache License 2.0, see `Sobolev/DeGiorgi/NOTICE` and `LICENSE`).
Modified for the rigidity project:
* 2026-10-02 (port to Mathlib v4.34.1): module names `DeGiorgi.*` -> `Sobolev.DeGiorgi.*`.
-/

/-!
# Chapter 02: Unit-Ball Approximation

This module is the public entry point for the unit-ball approximation results.

It re-exports the detailed implementation from
`DeGiorgi.UnitBallApproximationCore`, so downstream files can import the
approximation material without depending on the internal proof layout.
-/
