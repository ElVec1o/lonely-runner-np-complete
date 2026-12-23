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
import LRSpectrumFull.CxBSM5
import LRSpectrumFull.CxBSM5b
import LRSpectrumFull.CxBSM5c
import LRSpectrumFull.CxBSM5d
import LRSpectrumFull.CxBSM5e
import LRSpectrumFull.CxBSM6
import LRSpectrumFull.CxBSM7
import LRSpectrumFull.CxBSM7b
import LRSpectrumFull.CxBSM7c
import LRSpectrumFull.CxBSM8
import LRSpectrumFull.CxBSM8b
import LRSpectrumFull.CxBSM8c
import LRSpectrumFull.CxBSM9
import LRSpectrumFull.TM2P
import LRSpectrumFull.TM2Pb
import LRSpectrumFull.TM2Q
import LRSpectrumFull.TM2Qb
import LRSpectrumFull.TM2R
import LRSpectrumFull.TM2S
import LRSpectrumFull.TM2T
import LRSpectrumFull.TM2U
import LRSpectrumFull.TM2V
import LRSpectrumFull.TM2W
import LRSpectrumFull.KarpSS
import LRSpectrumFull.KarpX1
import LRSpectrumFull.KarpCSP
import LRSpectrumFull.CLDefs
import LRSpectrumFull.CLStep
import LRSpectrumFull.CLInst
import LRSpectrumFull.CLInst2
import LRSpectrumFull.CLSound
import LRSpectrumFull.CLSound2
import LRSpectrumFull.CLComplete
import LRSpectrumFull.CLComplete2
import LRSpectrumFull.CLPTime
import LRSpectrumFull.NPComplete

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
  let mods : List Name := [`LRSpectrumFull.LonelyNP, `LRSpectrumFull.LonelyNPSharp, `LRSpectrumFull.LonelyNPRegime, `LRSpectrumFull.LonelyNPWide, `LRSpectrumFull.LonelyNPGap, `LRSpectrumFull.LonelyNPGap2, `LRSpectrumFull.LonelyNPWindow, `LRSpectrumFull.LonelyNPPin, `LRSpectrumFull.LonelySpec, `LRSpectrumFull.LonelyNPDP, `LRSpectrumFull.LonelyNPDP2, `LRSpectrumFull.LonelyNPCoprime, `LRSpectrumFull.LonelyNPNS, `LRSpectrumFull.LonelyNPNS2, `LRSpectrumFull.LonelyNPNS2b, `LRSpectrumFull.LonelyNPNS2c, `LRSpectrumFull.LonelyNPSearch, `LRSpectrumFull.LonelyNPSearch2, `LRSpectrumFull.LonelyNPReg2, `LRSpectrumFull.LonelyNPReg2b, `LRSpectrumFull.LonelyNPCnf, `LRSpectrumFull.LonelyNPCnf2, `LRSpectrumFull.CxCore, `LRSpectrumFull.CxNP, `LRSpectrumFull.CxLib, `LRSpectrumFull.CxRed, `LRSpectrumFull.CxGap, `LRSpectrumFull.CxGap2, `LRSpectrumFull.CxGap3, `LRSpectrumFull.CxGap4, `LRSpectrumFull.CxGap5, `LRSpectrumFull.CxGap5b, `LRSpectrumFull.CxGap5c, `LRSpectrumFull.CxGap5d, `LRSpectrumFull.LonelySpec2, `LRSpectrumFull.CxGapExp, `LRSpectrumFull.LonelyNPFixed, `LRSpectrumFull.LonelyNPCert10Data, `LRSpectrumFull.LonelyNPCert10, `LRSpectrumFull.LonelyNPCop110, `LRSpectrumFull.LonelyNPHunter, `LRSpectrumFull.LonelyNPHunter2, `LRSpectrumFull.LonelyNPHunter3, `LRSpectrumFull.LonelyNPHunter4, `LRSpectrumFull.CxCost, `LRSpectrumFull.CxBSM, `LRSpectrumFull.CxBSM2, `LRSpectrumFull.CxBSM3, `LRSpectrumFull.CxBSM3b, `LRSpectrumFull.CxBSM3c, `LRSpectrumFull.CxBSM4, `LRSpectrumFull.CxBSM4b, `LRSpectrumFull.CxBSM5, `LRSpectrumFull.CxBSM5b, `LRSpectrumFull.CxBSM5c, `LRSpectrumFull.CxBSM5d, `LRSpectrumFull.CxBSM5e, `LRSpectrumFull.CxBSM6, `LRSpectrumFull.CxBSM7, `LRSpectrumFull.CxBSM7b, `LRSpectrumFull.CxBSM7c, `LRSpectrumFull.CxBSM8, `LRSpectrumFull.CxBSM8b, `LRSpectrumFull.CxBSM8c, `LRSpectrumFull.CxBSM9, `LRSpectrumFull.TM2P, `LRSpectrumFull.TM2Pb, `LRSpectrumFull.TM2Q, `LRSpectrumFull.TM2Qb, `LRSpectrumFull.TM2R, `LRSpectrumFull.TM2S, `LRSpectrumFull.TM2T, `LRSpectrumFull.TM2U, `LRSpectrumFull.TM2V, `LRSpectrumFull.TM2W, `LRSpectrumFull.KarpSS, `LRSpectrumFull.KarpX1, `LRSpectrumFull.KarpCSP, `LRSpectrumFull.CLDefs, `LRSpectrumFull.CLStep, `LRSpectrumFull.CLInst, `LRSpectrumFull.CLInst2, `LRSpectrumFull.CLSound, `LRSpectrumFull.CLSound2, `LRSpectrumFull.CLComplete, `LRSpectrumFull.CLComplete2, `LRSpectrumFull.CLPTime, `LRSpectrumFull.NPComplete]
  for m in mods do
    IO.println (← AxiomAudit.auditModule m)
