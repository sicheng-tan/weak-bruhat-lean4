import WeakBruhat

/-!
# Axiom audit for flagship theorems in `weak-bruhat-lean4`

Every declaration checked below must depend strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool` / `native_decide`).
-/

-- Type A_n: Fan Wei (2012) & Master Inflation Law
#print axioms WeakBruhat.rankGen_mul_eq_qFact_of_separable
#print axioms WeakBruhat.rankGenLower_inflatePerm

-- Type A_n: Complete Sharp Hierarchy 26(a)/(b)/(c)
#print axioms WeakBruhat.strict_hierarchy_26abc

-- Type A_n: Universal Self-Duality Obstruction & Simple Non-Self-Dual Infinite Families
#print axioms WeakBruhat.adjPosDescentCount_eq_val_of_isSelfDualLowerInterval
#print axioms WeakBruhat.exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact_of_ge_seven
#print axioms WeakBruhat.rankGenLower_genSpiralPerm
#print axioms WeakBruhat.rankGenLower_muPerm
#print axioms WeakBruhat.not_isCyclotomicProduct_perm2614753
#print axioms WeakBruhat.not_isCyclotomicProduct_omega4Perm_of_prime_dvd

-- Type A_n: Disproof of Universal Lower-Interval Unimodality (n = 12)
#print axioms WeakBruhat.not_allLowerIntervalUnimodalConjecture_12

-- Type B_n: Problem 26(d) Separating-Tree Splitting, Complete Sharp Hierarchy, and Disproof (n = 9)
#print axioms WeakBruhat.rankGenB_mul_eq_poincareB_of_separatingTreeB
#print axioms WeakBruhat.eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul
#print axioms WeakBruhat.b3_polynomial_set_separation
#print axioms WeakBruhat.isRankSymmetricUnimodalB_invFamilyI
#print axioms WeakBruhat.strict_hierarchy_26B
#print axioms WeakBruhat.not_allLowerIntervalUnimodalConjectureB_9

-- Unimodality of arbitrary intervals, including the sharp thresholds and witnesses
#print axioms WeakBruhat.rankGenInterval_eq_lower
#print axioms WeakBruhat.rankGenIntervalB_eq_lower
#print axioms WeakBruhat.not_isRankSymmetric_perm12
#print axioms WeakBruhat.allLowerIntervalUnimodalConjecture_iff_le_eleven
#print axioms WeakBruhat.allIntervalsUnimodal_iff_le_eleven
#print axioms WeakBruhat.exists_nonsymmetric_nonunimodal_iff_ge_twelve
#print axioms WeakBruhat.nonsymmetricIntervalsUnimodal_iff_le_eleven
#print axioms WeakBruhat.rankSymmetricUnimodal_allIntervals_le_eleven
#print axioms WeakBruhat.allLowerIntervalUnimodalConjectureB_iff_le_five
#print axioms WeakBruhat.allIntervalsUnimodalB_iff_le_five
#print axioms WeakBruhat.exists_nonsymmetric_nonunimodalB_iff_ge_six
#print axioms WeakBruhat.nonsymmetricIntervalsUnimodalB_iff_le_five
#print axioms WeakBruhat.rankSymmetricUnimodalConjectureB_iff_le_seven
#print axioms WeakBruhat.rankSymmetricUnimodal_allIntervalsB_iff_le_seven
#print axioms WeakBruhat.exists_rankSymmetric_not_unimodalB_iff_ge_eight
#print axioms WeakBruhat.rank_sequence_permB6
#print axioms WeakBruhat.rank_sequence_permB8Valley
