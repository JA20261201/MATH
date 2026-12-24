import Lean
import Lean.Replay

/-! Kernel replay of the new proof objects, adapted with attribution from
Junho Yeo's Replay.lean (MIT license). The reference environment includes
pinned upstream ATG and Mathlib dependencies, but no new modules. -/
open Lean

private def projectModule (n : Name) : Bool :=
  ([`IncidentEnergy, `PrincipalDeletion, `RegularHarmonic, `RegularNonzero, `SchurGap, `SignConnectivity, `YeoInductionCore, `ActiveConnected, `ComponentAccounting, `IncidentSigns, `PathEnergy, `RegularCofactor, `RegularMinor, `YeoBoundaryInduction, `YeoInduction, `BoundaryMatrix, `RegularBlock, `UnsignedRegular, `YeoMatrixBridge, `RegularExponent, `YeoIncidentBridge, `YeoAssembly, `YeoFinal, `YeoRealClosure, `YeoMain, `HighPrecisionStrict, `HighPrecisionScalar, `HighPrecisionConstants, `HighPrecisionFiniteFilter, `TorsionScalar, `TerminalScalar, `Q31Arithmetic, `TorsionKernel, `ProjectionRemoval, `TransposeTorsion, `StackedVolume ] : List Name).contains n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `YeoMain}, {module := `HighPrecisionStrict}, {module := `HighPrecisionScalar}, {module := `HighPrecisionConstants}, {module := `HighPrecisionFiniteFilter}, {module := `TorsionScalar}, {module := `TerminalScalar}, {module := `Q31Arithmetic}, {module := `TorsionKernel}, {module := `ProjectionRemoval}, {module := `TransposeTorsion}, {module := `StackedVolume}] {}
  let mut deps : Array Import := #[]
  let mut count := 0
  let mut proofCount := 0
  let mut entries : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if !projectModule mod then continue
    count := count + 1
    for imp in data.imports do
      if !projectModule imp.module && !deps.any (·.module == imp.module) then
        deps := deps.push imp
    for ci in data.constants do
      if ci.isAxiom then throw (IO.userError s!"unexpected axiom: {ci.name}")
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw (IO.userError s!"unsafe theorem: {ci.name}")
        continue
      if let some prev := entries[ci.name]? then
        unless prev.type == ci.type && prev.value? == ci.value? &&
            prev.levelParams == ci.levelParams do
          throw (IO.userError s!"conflicting entries for {ci.name}")
        continue
      if ci.isTheorem then proofCount := proofCount + 1
      entries := entries.insert ci.name ci
  if proofCount == 0 then throw (IO.userError "no project proofs")
  let depsEnv ← importModules deps {}
  if depsEnv.header.moduleNames.any projectModule then
    throw (IO.userError "unexpected new proof import in reference environment")
  for (nm,_) in entries do
    if depsEnv.contains nm then throw (IO.userError s!"name already present: {nm}")
  IO.println s!"Lean {Lean.versionString}: {count} modules, {proofCount} distinct theorem objects"
  (← IO.getStdout).flush
  let checked ← depsEnv.toKernelEnv.replay entries
  for (nm,_) in entries do
    unless (checked.find? nm).isSome do throw (IO.userError s!"missing declaration: {nm}")
  for mod in src.header.moduleNames do
    if projectModule mod then IO.println s!"replayed {mod}"
  IO.println s!"PASS: {entries.size} project declarations present after kernel replay."
