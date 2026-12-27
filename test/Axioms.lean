import Pesin
import Lean

/- Audit every declaration in each source module, including private helpers.
The root file contains imports only. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let sources : Array Name := #[
    `Pesin.CrossError,
    `Pesin.CrossOrbit,
    `Pesin.DerivativeCriterion,
    `Pesin.FastGraph,
    `Pesin.GraphLipschitz,
    `Pesin.LinearOrbit,
    `Pesin.Parabola,
    `Pesin.Parametrization,
    `Pesin.SequencePicard,
    `Pesin.SmoothOrbit,
    `Pesin.StrictCalculus,
    `Pesin.StrictOrbit,
    `Pesin.Tangent,
    `Pesin.Tube,
    `Pesin.UpdateBound,
    `Pesin.WeightedChart,
    `Pesin.WeightedOrbit,
    `Pesin.WeightedUpdate,
    `Pesin.Window]
  let env ← getEnv
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless sources.contains mod do continue
    counts := counts.insert mod (counts.getD mod 0 + 1)
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl} ({mod})"
    total := total + 1
  for mod in sources do
    unless counts.contains mod do throwError "No declarations checked in {mod}"
  logInfo m!"Axiom audit passed for {total} declarations across {sources.size} modules."
