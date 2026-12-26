"""Rebuild and jointly replay all spatial, lattice and sign modules against the pinned Lean checkout."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import shutil
import subprocess
import tomllib

root = Path(__file__).resolve().parent
logs = root / "verification"
logs.mkdir(exist_ok=True)
manifest = json.loads((root / "lake-manifest.json").read_text())
mods = tomllib.loads((root / "lakefile.toml").read_text())["lean_lib"][0]["roots"]
source_files = ["lakefile.toml", "lake-manifest.json", "lean-toolchain",
                "verify.py", "tools/Replay.lean", *(f"{m}.lean" for m in mods)]
env = dict(os.environ, LEAN_NUM_THREADS="4")
for key in ("LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH"):
    env.pop(key, None)
settings = ["-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-DmaxSynthPendingDepth=3"]


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(work, name, *args):
    path = logs / (name + ".log")
    with path.open("w") as f:
        result = subprocess.run(args, cwd=work, env=env, stdout=f, stderr=subprocess.STDOUT)
    text = path.read_text()
    check(result.returncode == 0 and not re.search(r"(?i)warning:|error:|panic", text),
          f"Review {path}")
    print(name, "OK", flush=True)
    return text


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decls(source):
    stack, names = [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
            stack.pop()
        match = re.match(r"^(?:@\[.*?\] )?(?:(?:private|noncomputable|protected) )*"
                         r"(?:def|abbrev|theorem|lemma|structure|instance|inductive) ([\w.']+)", line)
        if match:
            names.append(".".join([*stack,match[1]]))
    check(names and len(set(names)) == len(names), f"Review declarations {names}")
    return names


check(sorted(mods) == sorted(p.stem for p in root.glob("*.lean")), "Check module list")
(logs / "SOURCES.sha256").unlink(missing_ok=True)
with TemporaryDirectory(prefix="spatial-replay-") as temp:
    work = Path(temp)
    pkgs = (root / ".lake/packages").resolve(strict=True)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(pkgs, target_is_directory=True)
    (work / "tools").mkdir()
    for f in source_files:
        shutil.copyfile(root / f, work / f)
    for pkg in manifest["packages"]:
        actual = subprocess.check_output(["git", "-C", pkgs / pkg["name"], "rev-parse", "HEAD"],
                                         text=True).strip()
        check(actual == pkg["rev"], f'Wrong checkout of {pkg["name"]}')
    check(any(p["name"] == "mathlib" and p["rev"] == "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
              for p in manifest["packages"]), "Wrong Mathlib pin")
    check("version 4.37.1," in run(work, "version", "lean", "--version"), "Wrong Lean pin")
    run(work, "build", "lake", "build", *mods)
    lint = "import Mathlib\n" + "".join(f"import {m}\n" for m in mods)
    all_names = []
    replay = run(work, "kernel", "lake", "env", "lean", *settings, "--run",
                 "tools/Replay.lean", *mods)
    check([line for line in replay.splitlines() if line.startswith("queued ")]
          == ["queued " + m for m in mods], "Incomplete kernel replay")
    check(re.search(rf"Replayed [1-9]\d* constants from {len(mods)} modules\.", replay),
          "Missing kernel summary")

    def audit_module(m):
        src = (work / (m + ".lean")).read_text()
        names = decls(src)
        audit = src + "\n" + "".join(f"#check @{d}\n#print axioms {d}\n" for d in names)
        (work / f"Audit{m}.lean").write_text(audit)
        result = run(work, "audit-" + m, "lake", "env", "lean", *settings, f"Audit{m}.lean")
        for d in names:
            line = re.search(rf"'(?:_private\.Audit{m}\.\d+\.)?{re.escape(d)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result)
            check(line, "Missing audit for " + d)
            used = {w.strip() for w in (line.group(1) or "").split(",")} - {""}
            check(used <= {"propext", "Classical.choice", "Quot.sound"}, f"{d}: {used}")
        return names

    with ThreadPoolExecutor(max_workers=3) as pool:
        for names in pool.map(audit_module, mods):
            all_names.extend(names)
    for m in mods:
        lint += f"#lint in {m}\n#lint only unusedArguments in {m}\n"
    check({"LatticeLimit.weak_lattice", "LatticeLimit.weak_lattice_density",
           "LatticeLimit.eq_withDensity", "FiniteAtoms.domination", "FiniteAtoms.atom_tail",
           "FiniteAtoms.atom_sq", "FiniteAtoms.atom_sixteen", "TriangleRank.rank_bound", "VertexMotion.relative", "PolygonMotion.between",
           "AtomCorollaries.bothsign", "AtomCorollaries.crossing", "InfiniteRank.no_expansion",
           "SignWalsh.sign_point", "SignWalsh.sign_atom_sq", "SignWalsh.phase_sq",
           "SignWalsh.phase_gap", "SignWalsh.sign_interval", "MixedWalsh.degree_iff",
           "MixedWalsh.top_diff", "MixedWalsh.finiteprop", "MixedWalsh.pStar_bounds",
           "MixedWalsh.away_sixteen", "KernelRank.expansion", "KernelRank.kernel_infinite_rank",
           "KernelRank.operator_acts", "KernelRank.average_infinite_rank",
           "Exchange.exchange", "Exchange.vanish", "Exchange.telescope",
           "PassageAtoms.convert_diff", "PassageAtoms.faces", "PassageAtoms.bounds",
           "PassageAtoms.away", "PlaneNull.PlanesNull.infinite_rank",
           "LinkParity.Diagram.parity", "LinkParity.spatial_rank_bound",
           "EightTrials.euclidean", "EightTrials.signed_trials", "EightTrials.polygon_input",
           "CassonGauss.Expansion.bounds", "CassonGauss.Expansion.away",
           "CassonGauss.expansion", "CassonGauss.straight_estimates",
           "CassonGauss.spatial_estimates", "LinkParity.spatialLink_independent",
           "EightTrials.tie_strict", "EightTrials.spatial_trials",
           "GaussFormula.tour_coeff", "GaussFormula.conway_coeff_two",
           "LinkOriented.Drawing.exchange_independent", "BlockSampling.permutation_sampling",
           "BlockSampling.independent_sampling", "LatticeLimit.indeterminate_of_lower",
           "LatticeLimit.Decay.difference_bound", "LatticeLimit.wave_zero",
           "LatticeLimit.local_law", "GaussFormula.spatial_proposition",
           "LinkOriented.motion_invariant", "GaussFormula.invariant",
           "BlockSampling.block_sampling", "LatticeLimit.LocalApprox.envelope",
           "Trigap.trigap", "Trigap.delete_coordinates", "ExchangeMinor.low_valuation",
           "ExchangeMinor.spatial_probability", "ExchangeMinor.spatial_minor",
           "LinkOriented.ambient_polygons", "LinkOriented.ambient_isotopy",
           "LatticeLimit.Gradient.atom_square", "LatticeLimit.Gradient.band",
           "LatticeLimit.shape", "LatticeLimit.quadratic_law",
           "LatticeLimit.LocalApprox.periodized", "LatticeLimit.Decay.residue",
           "LatticeLimit.subcritical", "ShuffleCS.six", "ShuffleCS.order_bound",
           "ShuffleCS.shuffle", "ShuffleCS.fraction_mean", "ShuffleCS.deficient_bound",
           "ShuffleCS.from_entries", "ShuffleCS.of_ordered", "ShuffleCS.role_bits",
           "ShuffleCS.tour_rows", "ShuffleCS.two_arrow_order", "ShuffleCS.arrow_tour",
           "LatticeLimit.vertexLaw.local_law", "DyadicPack.total_bound",
           "DyadicPack.dyadic_packing", "DyadicBridge.packing", "SharpTour.scales",
           "SharpTour.grid_bound", "SharpTour.atom_grid", "SharpTour.residue_grid",
           "SharpTour.upper", "SharpTour.spatial", "TourObservable.ae_regular",
           "TourObservable.measurable_camera", "TourObservable.class_estimates",
           "SharpTour.random", "SharpTour.straight_upper",
           "StraightTour.second_moment", "StraightTour.headline", "StraightTour.coefficients",
           "StraightTour.projected_headline", "StraightTour.random_coefficients",
           "TourObservable.clear_exists", "TourObservable.regular_isotopy",
           "StraightTour.general_dense", "StraightTour.regularize", "StraightTour.embedded_headline",
           "StraightTour.polygon_embedding", "StraightTour.Transport.polygon_ambient",
           "StraightTour.cyclic_card", "StraightTour.cyclic_law", "StraightTour.cyclic_headline",
           "StraightTour.class_bounds", "StraightTour.coherent_iff", "StraightTour.coherent_classes",
           "GaussFormula.quadratic_system", "StraightConway.PolyakViro",
           "StraightConway.PolyakViro.coherent", "StraightConway.share",
           "StraightConway.straight_headline", "StraightConway.straight_types",
           "StraightConway.straight_crossing", "StraightConway.straight_finite",
           "StraightConway.any_frame"} <= set(all_names), "Missing target")
    (work / "Style.lean").write_text(lint)
    result = run(work, "lint", "lake", "env", "lean", *settings, "Style.lean")
    check(result.count("All linting checks passed!") == 2 * len(mods), "Missing lint output")
    for f in source_files:
        check(digest(root / f) == digest(work / f), f"{f} changed during verification")
    (logs / "SOURCES.sha256").write_text("".join(
        f"{digest(work / f)}  {f}\n" for f in sorted(source_files)))
    print(f"Verified {len(all_names)} declarations across {len(mods)} modules.")
