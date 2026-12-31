"""In Mathlib v4.37.1, run lake env python3 /path/to/MATH/verify_lean.py."""
import json
import os
import re
import shutil
import subprocess
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.1"
MATHLIB_PIN = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"


def verify_toolchain():
    """Fail closed unless the current Lake/Mathlib checkout matches the canonical pin."""
    if (ROOT / "lean-toolchain").read_text().strip() != LEAN_TOOLCHAIN:
        raise SystemExit("Repository Lean lock changed; review all replay routes")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if not version.startswith("Lean (version 4.37.1,"):
        raise SystemExit("Expected Lean 4.37.1")
    checkout = Path.cwd()
    if not (checkout / "Mathlib").is_dir():
        raise SystemExit("Run in the pinned Mathlib checkout: lake env python3 /path/to/MATH/verify_lean.py")
    if subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() != MATHLIB_PIN:
        raise SystemExit("Mathlib checkout does not match the canonical commit")
    if (checkout / "lean-toolchain").read_text().strip() != LEAN_TOOLCHAIN:
        raise SystemExit("Mathlib Lean lock does not match the repository")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# Fail if a module or any of the currently audited reports disappears.
MIN_REPORTS = {
    "OLS3BinaryEnergyEight": 8,
    "TernaryEnergy": 5,
    "TernarySmallDet": 4,
    "TernaryMinor": 3,
    "TernaryMatrixBridge": 5,
    "TernaryFourFactor": 3,
    "OLS3TernaryCubic": 8,
    "CriticalSupport": 8,
    "CriticalArrow": 7,
    "OARepeatedSlot": 10,
    "OA27": 6,
    "SixPairUnit": 13,
    "OLS3MatchedFive": 7,
    "KleinRankClassCertificates": 7,
    "ZeroDiagonalSplit": 4,
    "CriticalHankel": 7,
    "DeepPartialContact": 4,
    "ChainBase": 34,
    "ChainHeight": 8,
    "ChainFamily": 11,
    "NineChainCertificate": 8,
    "GroupLiftCertificates": 17,
    "AlternatingOutputEscapeV2": 2,
    "SingleCorner": 9,
    "Cycle21WeightedCRT": 13,
    "Cycle20FourSlot": 8,
    "Cycle20JordanHeight": 4,
    "Cycle20ProgressionFree": 3,
    "Cycle20Q2Bockstein": 7,
    "Cycle20WeightedIdentities": 6,
    "Cycle19PolynomialLift": 4,
    "Cycle19BinarySlice": 5,
    "Cycle19RankBudget": 6,
    "Cycle19SignedProduct": 5,
    "Cycle19TernaryGraph": 6,
    "Cycle18EvenOA": 8,
    "Cycle18GluingBoxes": 3,
    "Cycle18GluingGrade": 4,
    "Cycle18SchurPenalty": 6,
    "Cycle17RangeSmith": 1,
    "Cycle17Gluing": 3,
    "Cycle17GluingIndex": 5,
    "Cycle17GluingTransfer": 3,
    "Cycle17GluingSaturation": 4,
    "Cycle17HeightScalar": 3,
    "Cycle17Height": 3,
    "Cycle16CriticalCofactor": 9,
    "Cycle16MathlibMinor": 3,
    "Cycle16MaximalMinor": 7,
    "Cycle16MinorExistence": 4,
    "Cycle16QRChain": 2,
    "Cycle16QRGram": 4,
    "Cycle16RealCofactor": 2,
    "Cycle16RealLog": 8,
    "Cycle16RealQR": 8,
    "Cycle16SmithCard": 4,
    "Cycle16SmithCoordinates": 10,
    "Cycle16SmithMinorBridge": 5,
    "Cycle16ThinQR": 6,
    "Cycle15CubicSocle": 7, "Cycle15CyclicSupport": 7, "Cycle15PrimitiveCubic": 5,
    "Cycle15GcdChords": 13, "Cycle15ValuationChords": 9, "Cycle15QRFrame": 9,
    "Cycle15QRAssembly": 6, "Cycle15SmithPower": 7, "Cycle15SmithGram": 5,
    "Cycle14BilinearBoundary": 4, "Cycle14ContextTransfer": 3, "Cycle14DiagonalCentroid": 5,
    "Cycle14OrbitTransfer": 7, "Cycle14QRCore": 12, "Cycle14QRChord": 7, "Cycle14SlotTransfer": 9,
    "KernelLayerCurvature": 5, "NilSmithLossAlgebra": 2, "SmithProfileThreshold": 6,
    "PrimaryGroupProfile": 6, "PrimaryConnecting": 3, "SingleSkewEdge": 2, "UnitPivot": 7, "WeightedMatching": 5, "StarSupportCounts": 9, "JointSupportCounts": 18, "NormOrbitTransferCounts": 3, "Cycle71Counts": 8, "Cycle72Deficit": 5, "Cycle72Continuous": 8, "Cycle73Core": 6, "Cycle73Twelve": 12, "Cycle74Reduction": 7, "Cycle74Transfer16": 12, "Cycle74Transfer20": 12, "Cycle74Combined": 6, "Cycle75Support": 2, "Cycle75LowSurplus": 4, "Cycle75Finite22": 6, "Cycle75SmithPackets": 6, "Cycle76Glue": 3, "Cycle76Perimeter": 2, "Cycle76LowSurplus8": 4, "Cycle76NilHorizon": 16, "Cycle76FiniteH": 6, "Cycle77DoubleNull": 6, "Cycle77FiniteH": 5, "Cycle78Borders": 10, "Cycle79Ideal": 8, "Cycle80Final": 6, "Cycle81Final": 4, "Cycle82Local": 5, "Cycle83Final": 7, "Cycle84Bounds": 10,
    "CHBase": 3, "CHAtom": 1, "CHBound": 3, "CHCut": 2, "CHParts": 8,
    "CHThree": 1, "CHRoute": 1, "CHFlow": 1,
    "CHHigh": 1, "CHCount": 1, "CHLift": 4, "CHSpreadExample": 1, "CHApply": 1,
    "CHExample": 2, "CHTriangles": 4, "CHSharp": 8,
    "CHBalance": 6, "CHCeiling": 3, "CHClash": 2, "CHContact": 2, "CHCyclicBound": 1,
    "CHDenseMatch": 2, "CHFullDegree": 3, "CHIsolated": 3, "CHMatching": 1,
    "CHMissing": 2, "CHMissingOut": 1, "CHNonExpanding": 1, "CHOpposite": 1, "CHPair": 1,
    "CHPotential": 1, "CHPrime": 2, "CHQuarter": 4, "CHRectangle": 1, "CHReduction": 1,
    "CHRegular": 3, "CHResidual": 1, "CHRow": 1, "CHSaturate": 2, "CHSeymour": 1,
    "CHSingleton": 2, "CHStrict": 2, "CHThreeBalance": 5, "CHTight": 6,
    "CHTournament": 1,
    "CHArbitraryThird": 2, "CHArithmetic": 3, "CHAtomOrbit": 2, "CHAtomQuotient": 4,
    "CHAtomTight": 4, "CHDenseArithmetic": 1, "CHDenseThird": 2, "CHFiniteTransfer": 2,
    "CHInCap": 3, "CHLargeObstruction": 4, "CHLex": 4, "CHPower": 4, "CHRounded": 3,
    "CHSingleArithmetic": 2, "CHSingleCount": 3, "CHSmallThird": 3, "CHUneven": 5,
    "CHUnevenOne": 1, "CHUnevenTwo": 1, "CHWeakArithmetic": 3,
    "CHDeficitFive": 1, "CHDeficitTwo": 2, "CHDivisorGap": 1, "CHFifteen": 1,
    "CHFiveArithmetic": 1, "CHFiveTraffic": 1, "CHHighDeficit": 1, "CHLargeExample": 4,
    "CHProfiles": 3, "CHResidueTwo": 1, "CHSharpThird": 3, "CHThreeExtra": 2,
    "CHTwoArithmetic": 2, "CHTwoTraffic": 1, "CHWeightedCount": 1, "CHWeightedUpper": 1,
    "CHBothFail": 1, "CHBothQuotients": 9, "CHCommonTarget": 2, "CHCutArithmetic": 7,
    "CHCutBounds": 2, "CHCutOrders": 1, "CHCutReduction": 1, "CHCutTest": 1, "CHCycle": 1,
    "CHExpandingArithmetic": 1, "CHExpandingExact": 1, "CHFiveSevenths": 2,
    "CHForcedContact": 1, "CHForcedQuotient": 3, "CHFourCover": 1, "CHFourWitness": 1,
    "CHJointArithmetic": 1, "CHJointCount": 3, "CHQuotientSteps": 3, "CHRatio": 2,
    "CHRatioArithmetic": 1, "CHReverseWindow": 5, "CHSecondContact": 2, "CHSevenFibers": 5,
    "CHSevenTriple": 1, "CHSeventyFivePoint": 1, "CHSixtySix": 1, "CHSixtySixPoint": 2,
    "CHSmallQuotient": 3, "CHThreeExtraAllOrders": 3, "CHThrough74": 4, "CHThrough98": 3,
    "CHWindow": 6, "CHWitnessCount": 3, "CHWitnessEscape": 1,
    "RankSavingLaw": 8, "RankSavingBounds": 8, "RankSavingBlocks": 13,
    "RankSavingScale": 6, "RankSavingXor": 4, "S3SixTerm": 2,
    "UniformBlocks": 1, "NoScaleCore": 2, "NoScaleBase": 2, "Unscaled": 4,
    "RankCertificate": 1, "CenteredBounds": 4,
    "GridPenalty": 2, "WeightedSuffices": 5, "WeightedMinimal": 3,
    "RankSavingWeighted": 4, "RankSavingFour": 10,
    "OLS3Upper": 4, "OLS3ComplexUpper": 2, "OLSPfaffian": 2,
    "OLSPfaffianRat": 2, "OLSTerminal": 48, "OA9ThirdLossFinite": 3,
    "OA9ThirdLossKernel": 3, "OA9ThirdLossSafeProjection": 6,
    "OA9ThirdLossFiber": 2, "OA9ThirdLossInverseCongruence": 2,
}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")
PRINT = re.compile(r"#print\s+axioms\s+([^\s]+)")
REPORT = re.compile(r"'(.+)' (?:depends on axioms:\s*\[(.*?)\]|does not depend on any axioms)", re.S)
# Outside block comments, skip line comments, raw strings and escaped quotes.
SKIP = re.compile(r'/-|--[^\n]*|\br(#+)".*?"\1|"(?:\\.|[^"\\])*"|\'(?:"|\\.)\'', re.S)
BLOCK = re.compile(r"/-|-/")


def clean(text):
    """Mask comments (including nested /- ... -/) and literals, preserving lines."""
    pos = 0
    pieces = []
    while match := SKIP.search(text, pos):
        pieces.append(text[pos:match.start()])
        pos = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                token = BLOCK.search(text, pos)
                if not token:
                    raise SystemExit("Unterminated Lean comment")
                depth += 1 if token[0] == "/-" else -1
                pos = token.end()
        pieces.append(re.sub(r"[^\n]", " ", text[match.start():pos]))
    return "".join(pieces) + text[pos:]


def scan(path):
    code = clean(path.read_text(encoding="utf-8"))
    if bad := FORBIDDEN.search(code):
        line = code.count("\n", 0, bad.start()) + 1
        raise SystemExit(f"{path.name}:{line}: forbidden token {bad[0]}")
    expected = {code.count("\n", 0, m.start()) + 1: m[1] for m in PRINT.finditer(code)}
    if len(expected) < MIN_REPORTS.get(path.stem, 1):
        raise SystemExit(f"{path.name}: missing #print axioms checks")
    return expected


def audit(module, output, expected):
    """Match each requested report by source line and (possibly qualified) name."""
    pending = expected.copy()
    for line in output.splitlines():
        item = json.loads(line)
        data = item["data"]
        print(data, flush=True)
        at = item["pos"]["line"]
        if at not in pending:
            continue
        report = REPORT.fullmatch(data)
        if not report or not ("." + report[1]).endswith("." + pending[at]):
            raise SystemExit(f"{module}:{at}: unexpected axiom report")
        names = {name.strip() for name in (report[2] or "").split(",") if name.strip()}
        if extra := names - ALLOWED:
            raise SystemExit(f"{module}:{at}: unexpected axioms {sorted(extra)}")
        del pending[at]
    if pending:
        raise SystemExit(f"{module}: missing axiom reports {pending}")


def verify(work):
    paths = sorted(ROOT.glob("*.lean")) + sorted((ROOT / "lean").glob("*.lean"))
    sources = {p.stem: p for p in paths}
    if len(sources) != len(paths):
        raise SystemExit("Duplicate Lean module name")
    if missing := MIN_REPORTS.keys() - sources.keys():
        raise SystemExit(f"Missing modules: {sorted(missing)}")
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env[key] = os.pathsep.join(filter(None, [str(work), env.get(key)]))
    for path in sources.values():
        shutil.copyfile(path, work / path.name)
    checks = {mod: scan(work / src.name) for mod, src in sources.items()}
    # Ask Lean's own import parser. Only the local sources need compiling.
    graph = TopologicalSorter()
    for mod, src in sources.items():
        deps = subprocess.check_output(["lean", "--src-deps", work / src.name], env=env, text=True)
        graph.add(mod, *(p.stem for p in map(Path, deps.splitlines()) if p.parent == work))
    for mod in graph.static_order():
        print(f"\nChecking {mod}", flush=True)
        result = subprocess.run(
            ["lean", "--json", f"--root={work}", "-DwarningAsError=true",
             "-o", work / f"{mod}.olean", work / f"{mod}.lean"],
            stdout=subprocess.PIPE, env=env, text=True,
        )
        if result.returncode:
            raise SystemExit(result.stdout or f"Lean failed for {mod}")
        audit(mod, result.stdout, checks[mod])
        subprocess.run(["leanchecker", "-v", mod], env=env, check=True)
    print(f"PASS: {len(sources)} modules replayed, {sum(map(len, checks.values()))} axiom checks")


if __name__ == "__main__":
    verify_toolchain()
    with TemporaryDirectory() as tmp:
        verify(Path(tmp).resolve())
