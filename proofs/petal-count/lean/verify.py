"""Rebuild against the pinned .lake/packages and log checks in verification/."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
PACKAGES = (ROOT / ".lake/packages").resolve(strict=True)
LOGS = ROOT / "verification"
PIN = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
# Required public targets for each module.
MODULES = {
    "AmbientEmbedCircle": {"circle_of_arcs"},
    "AmbientEmbedArc": {"polygon_section_embedding"},
    "AmbientEmbed": {"star_embedding", "greatCircle_embedding"},
    "AmbientRegularCut": {"point_circle", "tangent_min", "separating_cut"},
    "AmbientRegularSlide": {"connector_motion"},
    "AmbientRegularDrawing": {"move_drawing"},
    "AmbientRegularStar": {"integer_drawing", "ordered_isotopy", "ordered_embedding",
                           "ordered_unknot", "ordered_probability"},
    "AmbientRegular": {"regular_point", "regular_spacing", "regular_isotopy",
                       "regular_embedding", "regular_unknot", "regular_probability"},
    "AmbientCore": {"Motion", "Moves", "carrier"},
    "AmbientChart": {"pair_chart", "single_chart"},
    "AmbientMotion": {"symm", "trans", "pull"},
    "AmbientShear": {"expand"},
    "AmbientCorner": {"corner"},
    "AmbientFaces": {"across_corner", "across_apex"},
    "AmbientCollapse": {"collapse"},
    "AmbientSphere": {"AmbientIsotopic", "onSphere", "toGreatCircle"},
    "AmbientSquare": {"square"},
    "AmbientPetal": {"unknot"},
    "AmbientSlide": {"motion", "of_slope"},
    "AmbientUnion": {"assemble"},
    "AmbientStar": {"circle", "tip"},
    "AmbientBend": {"open_page"},
    "AmbientChord": {"straighten"},
    "AmbientDiagram": {"to_diagram", "diagram"},
    "AmbientCoordinates": {"tip_order", "full_link"},
    "AmbientOrdinary": {"star", "star_unknot", "star_probability"},
    "PetalCyclic": {"Wins", "first_choice", "F", "neighbours_iff"},
    "PetalLinear": {"plan_of_wins", "wins_of_plan"},
    "PetalTimed": {"Ordered", "Timed"},
    "PetalCount": {"cut_bounds", "exists_reading", "cancellable_of_reading"},
    "PetalUpper": {"stageCount_upper", "finite_upper", "base_bound"},
    "PetalStages": {"timed_le", "timed_upper"},
    "PetalRepair": {"many_good", "no_extra"},
    "PetalInsert": {"insert_count", "count_zero_pos"},
    "PetalLayout": {"layoutOfGaps", "layoutOfGaps_inj", "layoutOfGaps_skip"},
    "PetalGaps": {"slice", "lower"},
    "PetalRate": {"growth_of_counts", "seed", "gap_bound"},
    "PetalSeries": {"coeff_count", "coefficient", "geom_inv"},
    "PetalMarks": {"marked_zero", "proper_sum", "marked_all"},
    "PetalPattern": {"contract", "pattern_count", "extract"},
    "PetalBlocks": {"marked_blocks", "double_root", "blockEquiv"},
    "PetalRecurrence": {"one", "recurrence", "cycliccount", "last", "step"},
    "PetalValues": {"values"},
    "PetalProbability": {"certificate", "certified_probability", "unknot_lower"},
    "PetalTriangle": {"Free", "Contracts", "Reduces", "square", "collapse"},
    "PetalGrid": {"polygon_induction", "star_step", "reduce", "petal_reduces", "probability_reduces"},
    "StretchAiry": {"airy_limit", "airy_limit_stageCount", "airy_limit_words", "stretched_exponential",
                    "airy_constant_bounds", "airyScale_bounds"},
    "StretchAiryDefs": {"airyScale", "Super", "Sub", "IsAiry"},
    "StretchAiryLower": {"lower_of_sub", "refined_ge_potential"},
    "StretchAiryLowerScale": {"exists_reachable", "gain_step"},
    "StretchAiryLowerStep": {"step_of_sub"},
    "StretchAiryODE": {"airyDecay", "eq_airyDecay_of_bounded"},
    "StretchAirySeries": {"hyp", "airy_eq_combination"},
    "StretchAiryTest": {"super_of_airy", "sub_of_airy"},
    "StretchAiryUpper": {"upper_of_super"},
    "StretchAiryUpperStep": {"super_step"},
    "StretchAiryUpperWalk": {"refined_le_of_super"},
    "StretchAiryZero": {"exists_airy", "airy_unique", "airy_proportional", "airy_zero_bounds", "neg", "isGreatest",
                        "isAiry_iff"},
    "StretchAltAlgebra": {"D", "forest_alternating", "stage_recurrence"},
    "StretchAltBad": {"bad_mean"},
    "StretchAltClean": {"Clean", "cleanSet", "clean_card"},
    "StretchAltGaps": {"comp", "pairs", "card_pairs"},
    "StretchAltLayer": {"layer_configs", "D_nonneg"},
    "StretchAltSharp": {"layer_sharp", "words_sharp", "counts_agree"},
    "StretchLower": {"test", "stageCount_lower_explicit"},
    "StretchLowerWalk": {"refined"},
    "StretchMain": {"loss", "count", "log_bounds"},
    "StretchUpperStage": {"stageCost_le_exp", "stageCount_le_of_super", "stageCount_le_of_potential"},
    "StretchUpperTwo": {"F_le_stageCount", "stageCount_two", "F_two"},
    "Theorem26": {"Move", "Elementary", "TrivialClass", "cancel", "transport"},
    "PetalGrowth": {"finite", "exponential", "growth"},
}
SOURCES = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py",
           *(f"{module}.lean" for module in MODULES)]
LEAN = ["lake", "env", "lean", "-j2", "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
ENV = os.environ.copy()
# Concurrent Mathlib imports can exhaust the system file table on macOS.
ENV.setdefault("LEAN_NUM_THREADS", "1")
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
    ENV.pop(key, None)


def verify(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(work, name, *command, append=False):
    log = LOGS / f"{name}.log"
    with log.open("ab" if append else "wb") as out:
        start = out.tell()
        status = subprocess.run(command, cwd=work, env=ENV, stdout=out, stderr=subprocess.STDOUT)
    verify(status.returncode == 0, f"{' '.join(command)} failed. See {log}")
    result = log.read_bytes()[start:].decode()
    verify(result.strip() and not re.search(r"(?i)warning:|panic|error:", result), f"Review output in {log}")
    print(name, result.splitlines()[-1], flush=True)
    return result


def check_pins(work):
    version = run(work, "toolchain", "lean", "--version")
    verify("version 4.37.1," in version, version)
    packages = json.loads((work / "lake-manifest.json").read_text())["packages"]
    verify(any(dep["name"] == "mathlib" for dep in packages), "Missing Mathlib dependency")
    for dep in packages:
        checkout = PACKAGES / dep["name"]
        actual = subprocess.check_output(
            ["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        verify(actual == dep["rev"], "Wrong checkout " + dep["name"])
        if dep["name"] == "mathlib":
            verify(actual == PIN, "Wrong Mathlib revision")
            verify((checkout / "lean-toolchain").read_text().strip() ==
                   (work / "lean-toolchain").read_text().strip(), "Mismatched Lean versions")


def declarations(module, source):
    stack, public, private = [], [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
            stack.pop()
        match = re.match(r"^(?:@\[.*?\] )?(private )?(?:noncomputable )?"
                         r"(?:def|abbrev|theorem|lemma|structure|instance|inductive) ([\w.']+)", line)
        if match:
            target = private if match[1] else public
            target.append(".".join([*stack, match[2]]))
    missing = MODULES[module] - {name.split(".")[-1] for name in public}
    verify(public and not missing, f"{module} missing targets {missing}")
    verify(len(set(public + private)) == len(public + private), f"Duplicate name in {module}")
    return public, private


def audit(work, filename, header, names, private=False):
    # Audit exports from fresh oleans. Private names require a same-source
    # driver with the original imports, followed by the check commands.
    commands = "".join(f"#check @{name}\n#print axioms {name}\n" for name in names)
    (work / filename).write_text(header + "\n" + commands)
    result = run(work, "audit", *LEAN, filename, append=private)
    prefix = rf"_private\.{Path(filename).stem}\.\d+\." if private else ""
    for name in names:
        verify(re.search(rf"^@?{re.escape(name)}\s*:", result, re.MULTILINE),
               f"Missing signature for {name}")
        line = re.search(rf"^'{prefix}{re.escape(name)}' (?:depends on axioms: \[([^\]]*)\]"
                         r"|does not depend on any axioms)$", result, re.MULTILINE)
        verify(line, f"Missing axiom audit for {name}")
        axioms = {x.strip() for x in (line.group(1) or "").split(",")} - {""}
        verify(axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"{name}: {axioms}")


def lint(work, module, count, append):
    filename = f"Style{module}.lean"
    (work / filename).write_text(f"import Mathlib\nimport {module}\n"
                                 f"#lint in {module}\n#lint only unusedArguments in {module}\n")
    result = run(work, "lint", *LEAN, filename, append=append)
    verify(result.count("All linting checks passed!") == 2, f"Incomplete lints for {module}")
    # Structures contribute checked projections and constructors to these counts.
    counts = re.findall(r"Found 0 errors in (\d+) declarations?", result)
    verify(len(counts) == 2 and counts[0] == counts[1] and int(counts[0]) >= count,
           f"{module}: expected at least {count} declarations, lint saw {counts}")


def main():
    roots = tomllib.loads((ROOT / "lakefile.toml").read_text())["lean_lib"][0]["roots"]
    verify(sorted(roots) == sorted(MODULES), "Lake roots differ from verification targets")
    verify(sorted(p.stem for p in ROOT.glob("*.lean")) == sorted(MODULES),
           "Unverified or missing source modules")
    LOGS.mkdir(exist_ok=True)
    hashes = LOGS / "SOURCES.sha256"
    hashes.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(prefix="petal-cancellation-") as folder:
        work = Path(folder)
        for path in SOURCES:
            shutil.copyfile(ROOT / path, work / path)
        (work / ".lake").mkdir()
        (work / ".lake/packages").symlink_to(PACKAGES, target_is_directory=True)
        check_pins(work)
        run(work, "build", "lake", "build", *MODULES)
        replay = run(work, "kernel", "lake", "env", "leanchecker", "--verbose", *MODULES)
        verify(sorted(replay.splitlines()) == sorted(f"replaying {m}" for m in MODULES),
               "Incomplete kernel replay")
        sources = {m: (work / f"{m}.lean").read_text() for m in MODULES}
        names = {m: declarations(m, source) for m, source in sources.items()}
        exported = [name for public, _ in names.values() for name in public]
        imports = "\n".join(f"import {m}" for m in MODULES)
        audit(work, "Audit.lean", imports, exported)
        total = len(exported)
        for index, (module, (public, private)) in enumerate(names.items()):
            if private:
                audit(work, f"Audit{module}.lean", sources[module], private, private=True)
                total += len(private)
            lint(work, module, len(public) + len(private), append=index > 0)
        for path in SOURCES:
            verify(digest(ROOT / path) == digest(work / path), f"Source changed during build: {path}")
        hashes.write_text("".join(f"{digest(work / path)}  {path}\n" for path in sorted(SOURCES)))
        print(f"Verified {total} declarations in {len(MODULES)} modules from fresh project outputs.")


if __name__ == "__main__":
    main()
