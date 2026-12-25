/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SmithConjecture35

/-!
# Axiom Verification for `SmithConjecture35`

Prints the exact axioms depended upon by the 74 explicitly listed public theorems and lemmas
in `SmithConjecture35.Abstract` (26), `SmithConjecture35.PermPoset` (36), and
`SmithConjecture35.Main` (12) (excluding the 25 public theorems and lemmas in
`SmithConjecture35.Sanity`, and including all 6 compared theorems matching `Challenge.lean`
and `comparator.json`). Only the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) are permitted.
-/

-- Abstract signed-cover framework (`SmithConjecture35.Abstract`)
#print axioms SmithConjecture35.Abstract.alt_eq_sum
#print axioms SmithConjecture35.Abstract.prod_ind
#print axioms SmithConjecture35.Abstract.sieve
#print axioms SmithConjecture35.Abstract.exchange
#print axioms SmithConjecture35.Abstract.alt_equiv
#print axioms SmithConjecture35.Abstract.alt_split
#print axioms SmithConjecture35.Abstract.alt_sub
#print axioms SmithConjecture35.Abstract.alt_mul_left
#print axioms SmithConjecture35.Abstract.alt_const
#print axioms SmithConjecture35.Abstract.alt_full
#print axioms SmithConjecture35.Abstract.marginal
#print axioms SmithConjecture35.Abstract.dual
#print axioms SmithConjecture35.Abstract.EZ_eq_of_equiv_fits
#print axioms SmithConjecture35.Abstract.fits_all
#print axioms SmithConjecture35.Abstract.fits_skip
#print axioms SmithConjecture35.Abstract.fits_none
#print axioms SmithConjecture35.Abstract.fits_either
#print axioms SmithConjecture35.Abstract.fits_join
#print axioms SmithConjecture35.Abstract.fits_cut
#print axioms SmithConjecture35.Abstract.flipSplit
#print axioms SmithConjecture35.Abstract.rotate
#print axioms SmithConjecture35.Abstract.alt_inner_step
#print axioms SmithConjecture35.Abstract.EZ_inner_step
#print axioms SmithConjecture35.Abstract.EZ_plain_step
#print axioms SmithConjecture35.Abstract.cancellation_general
#print axioms SmithConjecture35.Abstract.EZ_prepend_full

-- Permutation-poset bridge (`SmithConjecture35.PermPoset`)
#print axioms SmithConjecture35.directSum_castAdd
#print axioms SmithConjecture35.directSum_natAdd
#print axioms SmithConjecture35.directSum_lt_iff
#print axioms SmithConjecture35.directSum_ge_iff
#print axioms SmithConjecture35.permPow_one_apply
#print axioms SmithConjecture35.isSumIndecomposable_zero_ne_zero
#print axioms SmithConjecture35.isSumIndecomposable_last_ne_last
#print axioms SmithConjecture35.isSumIndecomposable_has_inversion
#print axioms SmithConjecture35.isSumIndecomposable_iff_no_directSum_aux
#print axioms SmithConjecture35.fits_permFam_iff
#print axioms SmithConjecture35.fits_permFam_zero
#print axioms SmithConjecture35.not_fits_permFam_of_gt
#print axioms SmithConjecture35.permEZ_eq_abstractEZ
#print axioms SmithConjecture35.position_avoidance_dual_aux
#print axioms SmithConjecture35.permEZ_congr
#print axioms SmithConjecture35.permEZ_of_gt
#print axioms SmithConjecture35.permEZ_zero_host
#print axioms SmithConjecture35.permEZ_zero_pattern
#print axioms SmithConjecture35.permEZ_self
#print axioms SmithConjecture35.fits_directSum_right
#print axioms SmithConjecture35.occ_indec_in_directSum
#print axioms SmithConjecture35.adjStep_directSum_left
#print axioms SmithConjecture35.adjStep_directSum_right
#print axioms SmithConjecture35.no_adjStep_cross_of_left_indec
#print axioms SmithConjecture35.no_adjStep_cross_of_right_indec
#print axioms SmithConjecture35.rightmost_embed_left
#print axioms SmithConjecture35.rightmost_embed_right
#print axioms SmithConjecture35.rightmost_concat
#print axioms SmithConjecture35.rightmost_self
#print axioms SmithConjecture35.restrict_rightmost_left
#print axioms SmithConjecture35.restrict_rightmost_right
#print axioms SmithConjecture35.fits_one_block
#print axioms SmithConjecture35.fits_inner_block
#print axioms SmithConjecture35.fits_two_block
#print axioms SmithConjecture35.fits_singleton_prefix
#print axioms SmithConjecture35.permPow_succ_left_eq

-- Main theorems and helpers (`SmithConjecture35.Main`)
#print axioms SmithConjecture35.position_avoidance_dual
#print axioms SmithConjecture35.isSumIndecomposable_iff_no_directSum
#print axioms SmithConjecture35.permEZ_one_block_rec
#print axioms SmithConjecture35.permEZ_inner_rec
#print axioms SmithConjecture35.two_block_cancellation
#print axioms SmithConjecture35.permEZ_pow_succ_pow_succ
#print axioms SmithConjecture35.permEZ_prefix_pow_succ
#print axioms SmithConjecture35.permEZ_inner_pow_succ
#print axioms SmithConjecture35.smith_conjecture_35
#print axioms SmithConjecture35.smith_prop_32
#print axioms SmithConjecture35.permEZ_inner_power_sum
#print axioms SmithConjecture35.permEZ_power_polynomial
