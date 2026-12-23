import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPWide
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2
import LRSpectrumFull.LonelyNPWindow
import LRSpectrumFull.LonelyNPPin
import LRSpectrumFull.LonelySpec
import LRSpectrumFull.LonelyNPDP
import LRSpectrumFull.LonelyNPDP2
import LRSpectrumFull.LonelyNPCoprime
import LRSpectrumFull.LonelyNPNS
import LRSpectrumFull.LonelyNPNS2
import LRSpectrumFull.LonelyNPNS2b
import LRSpectrumFull.LonelyNPNS2c
import LRSpectrumFull.LonelyNPSearch
import LRSpectrumFull.LonelyNPSearch2
import LRSpectrumFull.LonelyNPReg2
import LRSpectrumFull.LonelyNPReg2b
import LRSpectrumFull.LonelyNPCnf
import LRSpectrumFull.LonelyNPCnf2
import LRSpectrumFull.CxCore
import LRSpectrumFull.CxNP
import LRSpectrumFull.CxLib
import LRSpectrumFull.CxRed
import LRSpectrumFull.CxGap
import LRSpectrumFull.CxGap2
import LRSpectrumFull.CxGap3
import LRSpectrumFull.CxGap4
import LRSpectrumFull.CxGap5
import LRSpectrumFull.CxGap5b
import LRSpectrumFull.CxGap5c
import LRSpectrumFull.CxGap5d
import LRSpectrumFull.LonelySpec2
import LRSpectrumFull.CxGapExp
import LRSpectrumFull.LonelyNPFixed
import LRSpectrumFull.LonelyNPCert10Data
import LRSpectrumFull.LonelyNPCert10
import LRSpectrumFull.LonelyNPCop110
import LRSpectrumFull.LonelyNPHunter
import LRSpectrumFull.LonelyNPHunter2
import LRSpectrumFull.LonelyNPHunter3
import LRSpectrumFull.LonelyNPHunter4
import LRSpectrumFull.CxCost
import LRSpectrumFull.CxBSM
import LRSpectrumFull.CxBSM2
import LRSpectrumFull.CxBSM3
import LRSpectrumFull.CxBSM3b
import LRSpectrumFull.CxBSM3c
import LRSpectrumFull.CxBSM4
import LRSpectrumFull.CxBSM4b

/-!
# Axiom audit of the Lonely Runner / NP-hardness development

A checked assertion, not a printout.  For each listed module this file takes every
theorem declared in that module and asks the kernel which axioms it depends on
(`Lean.collectAxioms`).  The file FAILS TO COMPILE if any theorem depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound` (in particular on `sorryAx`
or on any `native_decide` axiom).  Compiling it without errors is the audit.
Run it from the Lean project root with `lake env lean LRSpectrumFull/AxiomAudit.lean`
after building the listed modules; the summary lines list the number of theorems
checked per module.
-/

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
  let mods : List Name := [`LRSpectrumFull.LonelyNP, `LRSpectrumFull.LonelyNPSharp, `LRSpectrumFull.LonelyNPRegime, `LRSpectrumFull.LonelyNPWide, `LRSpectrumFull.LonelyNPGap, `LRSpectrumFull.LonelyNPGap2, `LRSpectrumFull.LonelyNPWindow, `LRSpectrumFull.LonelyNPPin, `LRSpectrumFull.LonelySpec, `LRSpectrumFull.LonelyNPDP, `LRSpectrumFull.LonelyNPDP2, `LRSpectrumFull.LonelyNPCoprime, `LRSpectrumFull.LonelyNPNS, `LRSpectrumFull.LonelyNPNS2, `LRSpectrumFull.LonelyNPNS2b, `LRSpectrumFull.LonelyNPNS2c, `LRSpectrumFull.LonelyNPSearch, `LRSpectrumFull.LonelyNPSearch2, `LRSpectrumFull.LonelyNPReg2, `LRSpectrumFull.LonelyNPReg2b, `LRSpectrumFull.LonelyNPCnf, `LRSpectrumFull.LonelyNPCnf2, `LRSpectrumFull.CxCore, `LRSpectrumFull.CxNP, `LRSpectrumFull.CxLib, `LRSpectrumFull.CxRed, `LRSpectrumFull.CxGap, `LRSpectrumFull.CxGap2, `LRSpectrumFull.CxGap3, `LRSpectrumFull.CxGap4, `LRSpectrumFull.CxGap5, `LRSpectrumFull.CxGap5b, `LRSpectrumFull.CxGap5c, `LRSpectrumFull.CxGap5d, `LRSpectrumFull.LonelySpec2, `LRSpectrumFull.CxGapExp, `LRSpectrumFull.LonelyNPFixed, `LRSpectrumFull.LonelyNPCert10Data, `LRSpectrumFull.LonelyNPCert10, `LRSpectrumFull.LonelyNPCop110, `LRSpectrumFull.LonelyNPHunter, `LRSpectrumFull.LonelyNPHunter2, `LRSpectrumFull.LonelyNPHunter3, `LRSpectrumFull.LonelyNPHunter4, `LRSpectrumFull.CxCost, `LRSpectrumFull.CxBSM, `LRSpectrumFull.CxBSM2, `LRSpectrumFull.CxBSM3, `LRSpectrumFull.CxBSM3b, `LRSpectrumFull.CxBSM3c, `LRSpectrumFull.CxBSM4, `LRSpectrumFull.CxBSM4b]
  for m in mods do
    IO.println (← AxiomAudit.auditModule m)
