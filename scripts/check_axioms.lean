import Lean
import WeakBruhat

/-!
# Axiom audit for `weak-bruhat-lean4`

Every declaration checked below — both the 22 flagship theorems printed via
`#print axioms` and every theorem/lemma across all `WeakBruhat*` modules audited via
`Lean.collectAxioms` — must depend strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool` / `native_decide`).
-/

-- Type A_n: Fan Wei (2012) & Master Inflation Law
#print axioms WeakBruhat.rankGen_mul_eq_qFact_of_separable
#print axioms WeakBruhat.rankGenLower_inflatePerm

-- Type A_n: Complete Sharp Hierarchy 26(a)/(b)/(c)
#print axioms WeakBruhat.strict_hierarchy_26abc

-- Type A_n: Universal Self-Duality Obstruction & Simple Non-Self-Dual Infinite Families
#print axioms WeakBruhat.adjPosDescentCount_eq_val_of_isSelfDualLowerInterval
#print axioms WeakBruhat.valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval
#print axioms WeakBruhat.not_isSeparable_of_isSimple
#print axioms WeakBruhat.exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact_of_ge_seven
#print axioms WeakBruhat.rankGenLower_genSpiralPerm
#print axioms WeakBruhat.rankGenLower_muPerm
#print axioms WeakBruhat.not_isSelfDualLowerInterval_muPerm
#print axioms WeakBruhat.not_isSelfDualLowerInterval_alphaPerm
#print axioms WeakBruhat.not_isCyclotomicProduct_perm2614753
#print axioms WeakBruhat.not_isCyclotomicProduct_omega4Perm_of_prime_dvd
#print axioms WeakBruhat.exists_infinitely_many_not_isCyclotomicProduct_omega4Perm

-- Type A_n: Disproof of Universal Lower-Interval Unimodality (n = 12)
#print axioms WeakBruhat.not_allLowerIntervalUnimodalConjecture_12

-- Type B_n: Problem 26(d) Separating-Tree Splitting, Complete Sharp Hierarchy, and Disproof (n = 9)
#print axioms WeakBruhat.rankGenB_mul_eq_poincareB_of_separatingTreeB
#print axioms WeakBruhat.eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul
#print axioms WeakBruhat.b3_polynomial_set_separation
#print axioms WeakBruhat.isRankSymmetricUnimodalB_invFamilyI
#print axioms WeakBruhat.strict_hierarchy_26B
#print axioms WeakBruhat.hierarchyB_two_exact
#print axioms WeakBruhat.not_allLowerIntervalUnimodalConjectureB_9

-- Signed interval translation, witnesses, and both type B thresholds
#print axioms WeakBruhat.rankGenIntervalB_eq_lower
#print axioms WeakBruhat.allLowerIntervalUnimodalConjectureB_iff_le_five
#print axioms WeakBruhat.allIntervalsUnimodalB_iff_le_five
#print axioms WeakBruhat.exists_nonsymmetric_nonunimodalB_iff_ge_six
#print axioms WeakBruhat.nonsymmetricIntervalsUnimodalB_iff_le_five
#print axioms WeakBruhat.rankSymmetricUnimodalConjectureB_iff_le_seven
#print axioms WeakBruhat.rankSymmetricUnimodal_allIntervalsB_iff_le_seven
#print axioms WeakBruhat.exists_rankSymmetric_not_unimodalB_iff_ge_eight
#print axioms WeakBruhat.rank_sequence_permB6
#print axioms WeakBruhat.rank_sequence_permB8Valley

open Lean in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let allowed : NameSet :=
    NameSet.empty.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let count ← Elab.Command.liftCoreM do
    let mut checked : Nat := 0
    for (name, cinfo) in env.constants do
      match cinfo with
      | .thmInfo _ =>
        match env.getModuleIdxFor? name with
        | some modIdx =>
          let modName := modNames[modIdx]!
          if modName == `WeakBruhat || modName.getRoot == `WeakBruhat then
            let axioms ← collectAxioms name
            for ax in axioms do
              if !allowed.contains ax then
                throwError "Forbidden axiom `{ax}` used in theorem `{name}` (module `{modName}`)"
            checked := checked + 1
        | none => pure ()
      | _ => pure ()
    pure checked
  IO.println s!"Full-library axiom audit passed: {count} theorems verified."
