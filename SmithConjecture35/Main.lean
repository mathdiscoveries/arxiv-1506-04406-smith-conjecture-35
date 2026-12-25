/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import SmithConjecture35.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SmithConjecture35.Abstract
import SmithConjecture35.PermPoset

/-!
# Main Theorems for `SmithConjecture35`

Proves all 6 compared theorems in `Challenge.lean` and `comparator.json`:
1. `two_block_cancellation` — two-block cancellation identity for sum-indecomposable `α, λ` with
   `|λ| ≥ 2` and arbitrary (possibly empty) `β, π`.
2. `smith_conjecture_35` — Conjecture 35 of Jason P. Smith (`arXiv:1506.04406v3`, p. 16) for
   all positive exponents `m, n ≥ 1` (covering both `|λ| ≥ 2` and `|λ| = 1`).
3. `permEZ_power_polynomial` — exact closed-form polynomial in `EZ(α, λ)` for sum-indecomposable
   `α, λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`.
4. `smith_prop_32` — Smith's Proposition 32 formula for `EZ(λ^m, λ^n)` for sum-indecomposable `λ`
   with `|λ| ≥ 2` and `1 ≤ m ≤ n`.
5. `position_avoidance_dual` — the position-avoidance dual.
6. `isSumIndecomposable_iff_no_directSum` — equivalence of `IsSumIndecomposable π` (for `π ∈ S_n`)
   with `n > 0` and non-decomposability as a direct sum of two nonempty permutations.
-/

@[expose] public section

open scoped Classical

namespace SmithConjecture35

/-- **Claim 5 (Position-Avoidance Dual):** For all permutations `σ, π`,
`EZ(σ, π) = ∑ (-1)^|Fin n \ U|` over subsets `U ⊆ Fin n` containing no rightmost support of `σ`. -/
theorem position_avoidance_dual {k n : ℕ}
    (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) :
    permEZ σ π =
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.filter
          (fun U => ∀ S ∈ rightmostSupports σ π, ¬ S ⊆ U),
        (-1 : ℤ) ^ (Finset.univ \ U).card :=
  by
    rw [position_avoidance_dual_aux σ π]
    refine Finset.sum_congr (by ext U; simp) (fun U _ => ?_)
    exact congrArg ((-1 : ℤ) ^ ·) (congrArg Finset.card (by ext x; simp))

/-- **Claim 6 (Direct-Sum Characterization):** A permutation `π ∈ S_n` is sum-indecomposable
if and only if `n > 0` and it is not a direct sum of two nonempty permutations. -/
theorem isSumIndecomposable_iff_no_directSum {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSumIndecomposable π ↔
      0 < n ∧ ¬ ∃ (m k : ℕ) (h : m + k = n) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k)),
        0 < m ∧ 0 < k ∧ ∀ i : Fin (m + k), (π (Fin.cast h i)).1 = (directSum σ τ i).1 :=
  isSumIndecomposable_iff_no_directSum_aux π

/-- One-block recurrence: `EZ(λ ⊕ β, λ ⊕ π) = EZ(β, π) - EZ(λ ⊕ β, π)` for indecomposable `λ`
with `|λ| ≥ 2`. -/
theorem permEZ_one_block_rec {l b t : ℕ}
    (lam : Equiv.Perm (Fin l)) (β : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t))
    (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l) :
    permEZ (directSum lam β) (directSum lam π) =
      permEZ β π - permEZ (directSum lam β) π := by
  have : Nonempty (Fin l) := ⟨⟨0, hlam.1⟩⟩
  rw [permEZ_eq_abstractEZ, permEZ_eq_abstractEZ, permEZ_eq_abstractEZ]
  rw [Abstract.EZ_eq_of_equiv_fits finSumFinEquiv _ _ (fits_one_block hlam hl β π)]
  exact Abstract.EZ_plain_step (permFam β π) (permFam (directSum lam β) π)
    (fits_directSum_right lam β π)

/-- Inner one-block recurrence: for sum-indecomposable `α, λ` with `|λ| ≥ 2` and arbitrary
(possibly empty) `β, π`,
`EZ(α ⊕ (λ ⊕ β), λ ⊕ π) = EZ(α, λ) * (EZ(α ⊕ (λ ⊕ β), π) - EZ(λ ⊕ β, π))`. -/
theorem permEZ_inner_rec {a l b t : ℕ}
    (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
    (β : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t))
    (hα : IsSumIndecomposable α) (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l) :
    permEZ (directSum α (directSum lam β)) (directSum lam π) =
      permEZ α lam * (permEZ (directSum α (directSum lam β)) π - permEZ (directSum lam β) π) := by
  have : Nonempty (Fin l) := ⟨⟨0, hlam.1⟩⟩
  rw [permEZ_eq_abstractEZ, permEZ_eq_abstractEZ, permEZ_eq_abstractEZ, permEZ_eq_abstractEZ]
  rw [Abstract.EZ_eq_of_equiv_fits finSumFinEquiv _ _ (fits_inner_block hα hlam hl β π)]
  exact Abstract.EZ_inner_step (permFam α lam) (permFam (directSum lam β) π)
    (permFam (directSum α (directSum lam β)) π)
    (fits_directSum_right α (directSum lam β) π)

/-- **Claim 1 (Two-Block Cancellation Identity):** For sum-indecomposable `α`,
sum-indecomposable `λ` with `|λ| ≥ 2`, and arbitrary (possibly empty) `β, π`, putting
`q = λ ⊕ β` and `p = α ⊕ q` gives
`EZ(p, α ⊕ (λ ⊕ π)) - EZ(q, λ ⊕ π) = EZ(α, λ) * (EZ(q, π) - EZ(p, π))`. -/
theorem two_block_cancellation {a l b t : ℕ}
    (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
    (β : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t))
    (hα : IsSumIndecomposable α) (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l) :
    permEZ (directSum α (directSum lam β)) (directSum α (directSum lam π)) -
        permEZ (directSum lam β) (directSum lam π) =
      permEZ α lam * (permEZ (directSum lam β) π - permEZ (directSum α (directSum lam β)) π) := by
  have : Nonempty (Fin a) := ⟨⟨0, hα.1⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hlam.1⟩⟩
  rw [permEZ_eq_abstractEZ, permEZ_eq_abstractEZ, permEZ_eq_abstractEZ,
    permEZ_eq_abstractEZ, permEZ_eq_abstractEZ]
  let φ : Fin a ⊕ (Fin l ⊕ Fin t) ≃ Fin (a + (l + t)) :=
    (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv).trans finSumFinEquiv
  rw [Abstract.EZ_eq_of_equiv_fits φ _ _ (fits_two_block hα hlam hl β π)]
  rw [Abstract.EZ_eq_of_equiv_fits finSumFinEquiv _ _ (fits_one_block hlam hl β π)]
  exact Abstract.cancellation_general (Fin a) (permFam α lam) (permFam β π)
    (permFam (directSum lam β) π) (permFam (directSum α (directSum lam β)) π)
    (fits_directSum_right α (directSum lam β) π)

lemma permEZ_pow_succ_pow_succ {l : ℕ} (lam : Equiv.Perm (Fin l)) (m n : ℕ) :
    permEZ (permPow lam (m + 1)) (permPow lam (n + 1)) =
      permEZ (directSum lam (permPow lam m)) (directSum lam (permPow lam n)) :=
  permEZ_congr (by ring) (by ring)
    (permPow_succ_left_eq lam m) (permPow_succ_left_eq lam n)

private lemma directSum_permPow_succ_eq {a l : ℕ} (α : Equiv.Perm (Fin a))
    (lam : Equiv.Perm (Fin l)) (k : ℕ) (i : Fin (a + l * (k + 1))) :
    (directSum α (permPow lam (k + 1)) i).1 =
      (directSum α (directSum lam (permPow lam k)) (Fin.cast (by ring) i)).1 := by
  by_cases hi : i.1 < a
  · have hl : directSum α (permPow lam (k + 1)) i =
        directSum α (permPow lam (k + 1)) (Fin.castAdd (l * (k + 1)) ⟨i.1, hi⟩) :=
      congrArg _ (by ext; simp)
    have hr : directSum α (directSum lam (permPow lam k)) (Fin.cast (by ring) i) =
        directSum α (directSum lam (permPow lam k)) (Fin.castAdd (l + l * k) ⟨i.1, hi⟩) :=
      congrArg _ (by ext; simp)
    rw [hl, hr, directSum_castAdd, directSum_castAdd]
    simp only [Fin.val_castAdd]
  · have hsub : i.1 - a < l * (k + 1) := by have := i.2; omega
    have hl : directSum α (permPow lam (k + 1)) i =
        directSum α (permPow lam (k + 1)) (Fin.natAdd a ⟨i.1 - a, hsub⟩) :=
      congrArg _ (by ext; simp; omega)
    have hr : directSum α (directSum lam (permPow lam k)) (Fin.cast (by ring) i) =
        directSum α (directSum lam (permPow lam k))
          (Fin.natAdd a (Fin.cast (by ring) (⟨i.1 - a, hsub⟩ : Fin (l * (k + 1))))) :=
      congrArg _ (by ext; simp; omega)
    rw [hl, hr, directSum_natAdd, directSum_natAdd]
    simp only [Fin.val_natAdd]
    congr 1
    exact permPow_succ_left_eq lam k ⟨i.1 - a, hsub⟩

lemma permEZ_prefix_pow_succ {a l : ℕ} (α : Equiv.Perm (Fin a))
    (lam : Equiv.Perm (Fin l)) (m n : ℕ) :
    permEZ (directSum α (permPow lam (m + 1))) (directSum α (permPow lam (n + 1))) =
      permEZ (directSum α (directSum lam (permPow lam m)))
        (directSum α (directSum lam (permPow lam n))) :=
  permEZ_congr (by ring) (by ring)
    (directSum_permPow_succ_eq α lam m) (directSum_permPow_succ_eq α lam n)

lemma permEZ_inner_pow_succ {a l : ℕ} (α : Equiv.Perm (Fin a))
    (lam : Equiv.Perm (Fin l)) (m n : ℕ) :
    permEZ (directSum α (permPow lam (m + 1))) (permPow lam (n + 1)) =
      permEZ (directSum α (directSum lam (permPow lam m)))
        (directSum lam (permPow lam n)) :=
  permEZ_congr (by ring) (by ring)
    (directSum_permPow_succ_eq α lam m) (permPow_succ_left_eq lam n)

/-- **Claim 2 (Smith's Conjecture 35, `arXiv:1506.04406v3`, p. 16):** For any sum-indecomposable
`α, λ` with `EZ(α, λ) = 0` and all positive `m, n ≥ 1` (including both `|λ| ≥ 2` and `|λ| = 1`),
`EZ(α ⊕ λ^m, α ⊕ λ^n) = EZ(λ^m, λ^n)`. -/
theorem smith_conjecture_35 {a l : ℕ}
    (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
    (hα : IsSumIndecomposable α) (hlam : IsSumIndecomposable lam)
    (hzero : permEZ α lam = 0) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    permEZ (directSum α (permPow lam m)) (directSum α (permPow lam n)) =
      permEZ (permPow lam m) (permPow lam n) := by
  by_cases hl : 2 ≤ l
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [permEZ_prefix_pow_succ, permEZ_pow_succ_pow_succ]
    have h := two_block_cancellation α lam (permPow lam m') (permPow lam n') hα hlam hl
    rw [hzero, zero_mul] at h
    linarith
  · have hl1 : l = 1 := by have := hlam.1; omega
    subst hl1
    have hlam_eq : lam = Equiv.refl (Fin 1) := by
      ext i
      have h1 := (lam i).2
      have h2 := i.2
      omega
    subst hlam_eq
    by_cases ha : 2 ≤ a
    · have : Nonempty (Fin a) := ⟨⟨0, hα.1⟩⟩
      have : Nonempty (Fin (1 * n)) := ⟨⟨0, by omega⟩⟩
      rw [permEZ_eq_abstractEZ, permEZ_eq_abstractEZ]
      rw [Abstract.EZ_eq_of_equiv_fits finSumFinEquiv _ _ (fits_singleton_prefix hα ha)]
      exact Abstract.EZ_prepend_full
        (permFam (permPow (Equiv.refl (Fin 1)) m) (permPow (Equiv.refl (Fin 1)) n))
    · exfalso
      have ha1 : a = 1 := by have := hα.1; omega
      subst ha1
      have hα_eq : α = Equiv.refl (Fin 1) := by
        ext i
        have h1 := (α i).2
        have h2 := i.2
        omega
      subst hα_eq
      have hself := permEZ_self (Equiv.refl (Fin 1)) (by omega)
      omega

/-- **Claim 4 (Smith Proposition 32):** For sum-indecomposable `λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`,
`EZ(λ^m, λ^n) = (-1)^(n - m + 1) * C(n - 1, m - 1)`. -/
theorem smith_prop_32 {l : ℕ}
    (lam : Equiv.Perm (Fin l)) (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l)
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    permEZ (permPow lam m) (permPow lam n) =
      (-1 : ℤ) ^ (n - m + 1) * ((Nat.choose (n - 1) (m - 1) : ℕ) : ℤ) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases hmeq : m = n + 1
    · subst hmeq
      have hpos : 0 < l * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
      rw [permEZ_self _ hpos]
      simp
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [permEZ_pow_succ_pow_succ, permEZ_one_block_rec lam _ _ hlam hl]
      have hrec2 : permEZ (directSum lam (permPow lam m')) (permPow lam n) =
          permEZ (permPow lam (m' + 1)) (permPow lam n) :=
        (permEZ_congr (by ring) rfl (permPow_succ_left_eq lam m') (fun _ => rfl)).symm
      rw [hrec2]
      by_cases hm0 : m' = 0
      · subst hm0
        rw [permPow, permEZ_zero_pattern, ih 1 (by omega) (by omega)]
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
          Nat.add_sub_cancel, zero_sub]
        have hpow : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
        have heq : n - 1 + 1 = n := by omega
        rw [heq, ← hpow]
      · have ih1 := ih m' (by omega) (by omega)
        have ih2 := ih (m' + 1) (by omega) (by omega)
        rw [ih1, ih2]
        have hsub1 : n + 1 - (m' + 1) + 1 = n - m' + 1 := by omega
        have hsub2 : n - m' + 1 = (n - (m' + 1) + 1) + 1 := by omega
        have hn1 : n = (n - 1) + 1 := by omega
        have hm1 : m' = (m' - 1) + 1 := by omega
        have hchoose : Nat.choose n m' = Nat.choose (n - 1) (m' - 1) + Nat.choose (n - 1) m' := by
          conv_lhs => rw [hn1, hm1]
          rw [Nat.choose_succ_succ]
          congr 1
          rw [Nat.succ_eq_add_one, ← hm1]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        rw [hsub1, hchoose, Nat.cast_add, hsub2, pow_succ]
        ring

/-- Exact closed form for the inner cross-term `EZ(α ⊕ λ^m, λ^n)` (`|λ| ≥ 2`, `1 ≤ m ≤ n`). -/
lemma permEZ_inner_power_sum {a l : ℕ}
    (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
    (hα : IsSumIndecomposable α) (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l)
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    permEZ (directSum α (permPow lam m)) (permPow lam n) =
      - ∑ k ∈ Finset.range (n - m),
          (permEZ α lam) ^ (k + 1) * permEZ (permPow lam m) (permPow lam (n - 1 - k)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hmeq : m = n + 1
    · subst hmeq
      have hpos : 0 < l * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
      have hgt : l * (n + 1) < a + l * (n + 1) := by have := hα.1; omega
      rw [permEZ_of_gt _ _ hpos hgt]
      simp
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [permEZ_inner_pow_succ, permEZ_inner_rec α lam _ _ hα hlam hl]
      have h1 : permEZ (directSum α (directSum lam (permPow lam m'))) (permPow lam n) =
          permEZ (directSum α (permPow lam (m' + 1))) (permPow lam n) :=
        (permEZ_congr (by ring) rfl (directSum_permPow_succ_eq α lam m') (fun _ => rfl)).symm
      have h2 : permEZ (directSum lam (permPow lam m')) (permPow lam n) =
          permEZ (permPow lam (m' + 1)) (permPow lam n) :=
        (permEZ_congr (by ring) rfl (permPow_succ_left_eq lam m') (fun _ => rfl)).symm
      rw [h1, h2, ih (by omega)]
      have hrange : n + 1 - (m' + 1) = (n - (m' + 1)) + 1 := by omega
      rw [hrange, Finset.sum_range_succ']
      simp only [Nat.sub_zero, zero_add, pow_one]
      have hshift :
          (permEZ α lam) *
              (- ∑ k ∈ Finset.range (n - (m' + 1)),
                  (permEZ α lam) ^ (k + 1) * permEZ (permPow lam (m' + 1)) (permPow lam (n - 1 - k)) -
                permEZ (permPow lam (m' + 1)) (permPow lam n)) =
          - ((∑ k ∈ Finset.range (n - (m' + 1)),
                (permEZ α lam) ^ (k + 1 + 1) *
                  permEZ (permPow lam (m' + 1)) (permPow lam (n - (k + 1)))) +
              (permEZ α lam) * permEZ (permPow lam (m' + 1)) (permPow lam n)) := by
        rw [mul_sub, mul_neg, Finset.mul_sum]
        have hsum :
            ∑ k ∈ Finset.range (n - (m' + 1)),
              (permEZ α lam) * ((permEZ α lam) ^ (k + 1) *
                permEZ (permPow lam (m' + 1)) (permPow lam (n - 1 - k))) =
            ∑ k ∈ Finset.range (n - (m' + 1)),
              (permEZ α lam) ^ (k + 1 + 1) *
                permEZ (permPow lam (m' + 1)) (permPow lam (n - (k + 1))) := by
          apply Finset.sum_congr rfl
          intro k _
          have hsub : n - 1 - k = n - (k + 1) := by omega
          rw [hsub, pow_succ]
          ring
        rw [hsum]
        ring
      exact hshift

/-- **Claim 3 (Closed-Form Polynomial Formula):** For sum-indecomposable `α, λ` with `|λ| ≥ 2`
and `1 ≤ m ≤ n`, `EZ(α ⊕ λ^m, α ⊕ λ^n)` is an explicit polynomial in `EZ(α, λ)`. -/
theorem permEZ_power_polynomial {a l : ℕ}
    (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
    (hα : IsSumIndecomposable α) (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l)
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    permEZ (directSum α (permPow lam m)) (directSum α (permPow lam n)) =
      ∑ k ∈ Finset.range (n - m + 1),
        (-1 : ℤ) ^ (n - m + 1 - k) * ((Nat.choose (n - 1 - k) (m - 1) : ℕ) : ℤ) *
          (permEZ α lam) ^ k := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have htb := two_block_cancellation α lam (permPow lam m') (permPow lam n') hα hlam hl
  have hin := permEZ_inner_rec α lam (permPow lam m') (permPow lam n') hα hlam hl
  have hrel :
      permEZ (directSum α (permPow lam (m' + 1))) (directSum α (permPow lam (n' + 1))) =
        permEZ (permPow lam (m' + 1)) (permPow lam (n' + 1)) -
          permEZ (directSum α (permPow lam (m' + 1))) (permPow lam (n' + 1)) := by
    rw [permEZ_prefix_pow_succ, permEZ_pow_succ_pow_succ, permEZ_inner_pow_succ]
    rw [mul_sub] at htb hin
    linarith
  rw [hrel, permEZ_inner_power_sum α lam hα hlam hl (m' + 1) (n' + 1) hm hmn, sub_neg_eq_add]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_eq_add_one]
  conv_rhs => rw [add_comm]
  congr 1
  · exact smith_prop_32 lam hlam hl (m' + 1) (n' + 1) hm hmn
  · apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < n' + 1 - (m' + 1) := Finset.mem_range.mp hk
    have hmnk : m' + 1 ≤ n' + 1 - 1 - k := by omega
    rw [smith_prop_32 lam hlam hl (m' + 1) (n' + 1 - 1 - k) hm hmnk]
    have he1 : n' + 1 - 1 - k - (m' + 1) + 1 = n' + 1 - (m' + 1) + 1 - (k + 1) := by omega
    have he2 : n' + 1 - 1 - k - 1 = n' + 1 - 1 - (k + 1) := by omega
    rw [he1, he2]
    ring

end SmithConjecture35
