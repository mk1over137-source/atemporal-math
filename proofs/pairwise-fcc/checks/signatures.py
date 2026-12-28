"""Emit the v21 Lean import, binder, application and axiom queries from lean/."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "drivers"))
from lean_quality import code

# The two hashes cover the nine statement files (one heading edited) and the complete
# sorted multiset of non-import lines emitted by the v19 signatures script.
SPEC_HASH = "6e515e9f28a248f6389df7c799cd2f3e7e55cc3763322244dc4aae15f4660d87"
V19_QUERIES = "0855f746aaf4505aa4d16ebc608fe08a52c9d6b55ede8368b955b42400b6bc4a"
NEW_FCC = set("""
FccAllStars FccContactEstimate FccEliminateGap FccExceptionalBounds FccFindHexagon
FccFourGaps FccFull FccNoExceptional FccOrdinaryAngles FccRingAngles FccRingAxes
FccRingChoice FccRingCompletion FccRingDefs FccRingEdges FccRingList FccShellReduction
FccTwoAngles FccWithCover
FccMesh FccMeshVolume FccMeshBound FccMeshExits FccMeshConstants FccSurfaceGrid
""".split())
DECL = re.compile(r"^(?:@\[(?:simp|expose)\] )?(?:public )?(?:noncomputable )?"
                  r"(theorem|abbrev|def|lemma|instance|structure) ([^ :\n(]+)")
DIRECT = re.compile(r"^theorem (\w+) : (\w+Claim|assemblyTarget) :=")
ENDPOINTS = {
    "Fcc.Goel.coverNearProof": "Fcc.Goel.shellCoverNear",
    "Fcc.Goel.halesProof": "Fcc.Goel.Hales12",
    "Fcc.coerciveProof": "Fcc.coerciveClaim",
    "Fcc.surfaceProof": "Fcc.surfaceClaim",
    "Fcc.mainProof": "Fcc.mainClaim",
}
V19 = """#print Kissing3D.KissingBound3
#print Kissing3D.E3
#print Fcc.Point
#print Fcc.mainOfTwoInputs
#print Fcc.Goel.Hales12
#print Fcc.geometricRigidity
#check (Fcc.degreeOfKissing Kissing3D.kissingBound3 : Fcc.degreeClaim)
#check (Fcc.exposureOfDegree (Fcc.degreeOfKissing Kissing3D.kissingBound3) : Fcc.exposureClaim)
#check (Fcc.omittedOfDegree (Fcc.degreeOfKissing Kissing3D.kissingBound3) : Fcc.omittedClaim)
#print Fcc.layerPoint
#print Fcc.admissible
#print Fcc.mainClaim
#print Fcc.assemblyTarget
#print Fcc.mainOfHales
#print Fcc.rigidityProof
#check @Rigidity.FJMAffine.fjm_rotation
#print axioms Rigidity.FJMAffine.fjm_rotation
#print Sobolev.IsLipschitzSet
#print Rigidity.IsRotation
#print Rigidity.distSO
#check (Fcc.strainOfRigidity Fcc.rigidityProof : Fcc.bondStrainClaim)
#check (Fcc.mainOfHales : Fcc.Goel.Hales12 → Fcc.mainClaim)""".splitlines()
V20 = """#print Fcc.Goel.shellCountNear
#print Fcc.Goel.shellCoverNear
#print Fcc.Goel.shellClass
#check @PairCertificate.step1
#print axioms PairCertificate.step1
#check @PairCertificate.step2
#print axioms PairCertificate.step2
#check (PairCertificate.step1 : Fcc.Goel.shellCountNear)
#check (PairCertificate.step2 : Fcc.Goel.shellCoverNear)
#check (Fcc.Goel.countNearProof : Fcc.Goel.shellCountNear)
#check (Fcc.Goel.shellClassProof : Fcc.Goel.shellClass)
#check (Fcc.Goel.halesOfCover : Fcc.Goel.shellCoverNear → Fcc.Goel.Hales12)
#check (Fcc.mainOfCover : Fcc.Goel.shellCoverNear → Fcc.mainClaim)
#check (Fcc.mainOfHales Fcc.Goel.halesProof : Fcc.mainClaim)""".splitlines()


def compare_frozen(root: Path, files: dict[str, bytes]) -> None:
    fixed = root.parent / "versions/02/spec"
    spec = {p.name: p.read_bytes() for p in fixed.glob("*.lean")}
    manifest = "".join(f"{name} {sha256(spec[name]).hexdigest()}\n" for name in sorted(spec))
    if len(spec) != 9 or sha256(manifest.encode()).hexdigest() != SPEC_HASH:
        raise ValueError(f"Expected the nine v02 specifications in the v21 package in {fixed}")

    def canonical(data):
        # As in v19, ignore block comments and blank lines only.
        text = re.sub(r"/-.*?-/", "", data.decode(), flags=re.S)
        return [line for line in text.splitlines() if line.strip()]

    for name, data in spec.items():
        module = "FccAssembly" if name == "Assembly.lean" else Path(name).stem
        if canonical(data) != canonical(files[module]):
            raise ValueError(f"Frozen statement changed in {module}")


def queries(source: bytes) -> list[str]:
    # The reviewed Fcc* files use named namespaces, sometimes several per
    # file. A dot in a declaration name is relative to the active namespace.
    namespaces, result, direct = [], [], []
    for line in code(source.decode()).splitlines():
        if start := re.fullmatch(r"namespace (\S+)", line.strip()):
            namespaces.append(start[1])
        elif namespaces and line.strip() == "end " + namespaces[-1]:
            namespaces.pop()
        elif decl := DECL.match(line):
            name = ".".join([*namespaces, decl[2]])
            result.append("#check @" + name)
            if decl[1] in {"theorem", "lemma"}:
                result.append("#print axioms " + name)
            if target := DIRECT.match(line):
                direct.append(f"#check ({name} : Fcc.{target[2]})")
    if namespaces:
        raise ValueError(f"Unclosed namespace(s) {namespaces}")
    return result + direct


def applications():
    hk = "Kissing3D.kissingBound3"
    hh = "Fcc.Goel.halesProof"
    hd = f"(Fcc.degreeOfKissing {hk})"
    hp = f"(Fcc.patchOfPacking {hk} {hh})"
    hc = f"(Fcc.chartsOfRigidity {hd} {hp} Fcc.rigidityProof Fcc.poincareProof)"
    hb = "(Fcc.strainOfRigidity Fcc.rigidityProof)"
    terms = {
        "rawPatchClaim": f"Fcc.rawPatchOfClassification {hk} (Fcc.classifiedOfHales {hh})",
        "patchClaim": hp,
        "transportClaim": f"Fcc.transportOfPatch {hp}",
        "chartClaim": hc,
        "centreClaim": f"Fcc.centreOfChart {hd} {hc}",
        "stressClaim": f"Fcc.stressOfChart {hd} {hc} {hb}",
        "assemblyClaim": f"Fcc.assemblyOfGeometry {hd} {hp} {hc} {hb}",
        "lowerClaim": f"Fcc.lowerOfDegree {hd} Fcc.coerciveProof",
        "limitClaim": f"Fcc.limitOfCoercive {hd} Fcc.coerciveProof {hc}",
    }
    more = [f"#check ({expr} : Fcc.{name})" for name, expr in terms.items()]
    more.append("#check (Fcc.lowerFromEstimates Fcc.pruningProof Fcc.surfaceProof "
                "Fcc.coerciveProof : Fcc.lowerClaim)")
    more.append(f"#check (Fcc.mainOfCoercive {hd} Fcc.surfaceProof {hc} "
                "Fcc.coerciveProof : Fcc.mainClaim)")
    return more


def emit(root: Path, files: dict[str, bytes]) -> str:
    compare_frozen(root, files)
    if missing := NEW_FCC - files.keys():
        raise ValueError(f"Missing v20 modules {sorted(missing)}")
    common = ["open Fcc", "open scoped Classical"]
    old, current = [], []
    for module, source in files.items():
        if module.startswith("Fcc"):
            commands = queries(source)
            current.extend(commands)
            if module not in NEW_FCC:
                old.extend(commands)
    frozen = "".join(s + "\n" for s in sorted(common + old + V19))
    if sha256(frozen.encode()).hexdigest() != V19_QUERIES:
        raise ValueError("The v19 binder, application or axiom query set changed")
    for name in [*ENDPOINTS, "Fcc.Goel.Ring.ringOfValues", "Fcc.Goel.findHexagon",
                 "Fcc.Goel.Ring.Shell.finite", "Fcc.Goel.Ring.Arc.separated"]:
        if current.count("#check @" + name) != 1 or current.count("#print axioms " + name) != 1:
            raise ValueError(f"Expected one binder and one axiom query for {name}")
    extra = list(V20) + applications()
    for name, target in ENDPOINTS.items():
        typed = f"#check ({name} : {target})"
        if typed not in current:
            extra.append(typed)
        extra.append("#print " + name)
    lines = [*(f"import {m}" for m in files), *common, *current, *V19, *extra]
    if len(lines) != len(set(lines)):
        raise ValueError("Duplicate signature directive")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", required=True, help="write Lean source to stdout")
    parser.parse_args()
    from verify_lean import load_sources
    root = Path.cwd()
    sys.stdout.write(emit(root, load_sources(root)))
