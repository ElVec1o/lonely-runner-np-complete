import Lean
import NegSorry
import NegND
open Lean Elab Command

namespace AxiomAudit

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

def auditModule (m : Name) : CoreM String := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == m)
    | throwError "module {m} is not imported"
  let md := env.header.moduleData[idx]!
  let mut cnt := 0
  for n in md.constNames do
    if let some ci := env.find? n then
      if ci.isTheorem then
        cnt := cnt + 1
        let ax ← collectAxioms n
        for a in ax do
          unless standard.contains a do
            throwError "AXIOM AUDIT FAILED: {n} depends on {a}"
  return s!"{m}: {cnt} theorems checked, only standard axioms"

end AxiomAudit

#eval show CoreM Unit from do
  let mods : List Name := [`NegSorry, `NegND]
  for m in mods do
    IO.println (← AxiomAudit.auditModule m)
