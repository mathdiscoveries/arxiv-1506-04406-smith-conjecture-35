/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import SmithConjecture35

/-!
# Specification Sanity Tests and Hypothesis-Satisfiability Witnesses (`SmithConjecture35`)

Provides:
1. Named hypothesis-satisfiability witnesses for the 4 conditional compared theorems in
   `Challenge.lean` (plus binder-inhabitation checks for the 2 unconditional theorems),
   including the sum-indecomposable pair (`perm21`, `perm2413`) with `EZ(21, 2413) = 0`, where
   `rightmostSupports perm21 perm2413` has 3 distinct supports covering all 4 positions (not
   single-block in Smith's `arXiv:1506.04406v3`, Definition 26 sense of an uncovered position).
2. Affirmative and negative definition calibration tests for all 7 specification definitions
   (`directSum`, `permPow`, `IsSumIndecomposable`, `AdjStep`, `IsRightmostSupport`,
   `rightmostSupports`, `permEZ`).
-/

@[expose] public section

open scoped Classical

namespace SmithConjecture35.Sanity

/-- Permutation `1` in `S_1`. -/
def perm1 : Equiv.Perm (Fin 1) := Equiv.refl (Fin 1)

/-- Permutation `21` in `S_2`. -/
def perm21 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Permutation `2413` in `S_4` (0-indexed: `0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`). -/
def perm2413 : Equiv.Perm (Fin 4) :=
  { toFun := ![1, 3, 0, 2]
    invFun := ![2, 0, 3, 1]
    left_inv := by intro x; fin_cases x <;> rfl
    right_inv := by intro x; fin_cases x <;> rfl }

lemma perm21_indec : IsSumIndecomposable perm21 := by
  refine ⟨by omega, ?_⟩
  intro r hr0 hr2
  have hr1 : r = 1 := by omega
  subst hr1
  exact ⟨0, by decide, by decide⟩

lemma perm2413_indec : IsSumIndecomposable perm2413 := by
  refine ⟨by omega, ?_⟩
  intro r hr0 hr4
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

lemma perm2413_no_adj (i j : Fin 4) : ¬ AdjStep perm2413 i j := by
  fin_cases i <;> fin_cases j <;> simp [AdjStep, perm2413]

lemma rightmostSupports_perm21_perm2413 :
    rightmostSupports perm21 perm2413 =
      {{(0 : Fin 4), 2}, {(1 : Fin 4), 2}, {(1 : Fin 4), 3}} := by
  ext S
  simp only [rightmostSupports, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨f, hmono, hord, hsupp⟩, _⟩
    have hlt : f 0 < f 1 := hmono 0 1 (by decide)
    have hinv : perm2413 (f 1) < perm2413 (f 0) := (hord 1 0).mp (by decide)
    have hS : S = {f 0, f 1} := by
      ext x
      rw [hsupp x]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hS]
    generalize h0 : f 0 = a at hlt hinv ⊢
    generalize h1 : f 1 = b at hlt hinv ⊢
    fin_cases a <;> fin_cases b <;> simp_all [perm2413]
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨![0, 2], ?_, ?_, ?_⟩, fun i j hij => (perm2413_no_adj i j hij).elim⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      · intro a b; fin_cases a <;> fin_cases b <;> decide
      · intro x; fin_cases x
        · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp⟩
        · exact ⟨by simp, by rintro ⟨a, ha⟩; fin_cases a <;> simp at ha⟩
        · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by simp⟩
        · exact ⟨by simp, by rintro ⟨a, ha⟩; fin_cases a <;> simp at ha⟩
    · refine ⟨⟨![1, 2], ?_, ?_, ?_⟩, fun i j hij => (perm2413_no_adj i j hij).elim⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      · intro a b; fin_cases a <;> fin_cases b <;> decide
      · intro x; fin_cases x
        · exact ⟨by simp, by rintro ⟨a, ha⟩; fin_cases a <;> simp at ha⟩
        · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp⟩
        · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by simp⟩
        · exact ⟨by simp, by rintro ⟨a, ha⟩; fin_cases a <;> simp at ha⟩
    · refine ⟨⟨![1, 3], ?_, ?_, ?_⟩, fun i j hij => (perm2413_no_adj i j hij).elim⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      · intro a b; fin_cases a <;> fin_cases b <;> decide
      · intro x; fin_cases x
        · exact ⟨by simp, by rintro ⟨a, ha⟩; fin_cases a <;> simp at ha⟩
        · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by simp⟩
        · exact ⟨by simp, by rintro ⟨a, ha⟩; fin_cases a <;> simp at ha⟩
        · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by simp⟩

/-- Nontrivial witness: `EZ(21, 2413) = 0` with 3 nonempty covering rightmost supports. -/
lemma permEZ_perm21_perm2413 : permEZ perm21 perm2413 = 0 := by
  unfold permEZ
  rw [rightmostSupports_perm21_perm2413]
  let s1 : Finset (Fin 4) := {0, 2}
  let s2 : Finset (Fin 4) := {1, 2}
  let s3 : Finset (Fin 4) := {1, 3}
  have hcov : ({s1, s2, s3} : Finset (Finset (Fin 4))).powerset.filter
      (fun C => ∀ x : Fin 4, ∃ S ∈ C, x ∈ S) = {{s1, s3}, {s1, s2, s3}} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcov⟩
      have h0 : s1 ∈ C := by
        obtain ⟨S, hSC, h0S⟩ := hcov 0
        have hSm := hsub hSC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hSm
        rcases hSm with rfl | rfl | rfl
        · exact hSC
        · simp [s2] at h0S
        · simp [s3] at h0S
      have h3 : s3 ∈ C := by
        obtain ⟨S, hSC, h3S⟩ := hcov 3
        have hSm := hsub hSC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hSm
        rcases hSm with rfl | rfl | rfl
        · simp [s1] at h3S
        · simp [s2] at h3S
        · exact hSC
      by_cases h2 : s2 ∈ C
      · right
        ext S
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by simpa using hsub h,
          by rintro (rfl | rfl | rfl) <;> assumption⟩
      · left
        ext S
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          have hSm := hsub h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hSm
          rcases hSm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (h2 h).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> assumption
    · rintro (rfl | rfl)
      · refine ⟨by intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢; rcases hS with rfl | rfl <;> simp, ?_⟩
        intro x
        fin_cases x
        · exact ⟨s1, by simp, by simp [s1]⟩
        · exact ⟨s3, by simp, by simp [s3]⟩
        · exact ⟨s1, by simp, by simp [s1]⟩
        · exact ⟨s3, by simp, by simp [s3]⟩
      · refine ⟨Finset.Subset.refl _, ?_⟩
        intro x
        fin_cases x
        · exact ⟨s1, by simp, by simp [s1]⟩
        · exact ⟨s3, by simp, by simp [s3]⟩
        · exact ⟨s1, by simp, by simp [s1]⟩
        · exact ⟨s3, by simp, by simp [s3]⟩
  change ∑ C ∈ ({s1, s2, s3} : Finset (Finset (Fin 4))).powerset.filter
      (fun C => ∀ x : Fin 4, ∃ S ∈ C, x ∈ S), (-1 : ℤ) ^ C.card = 0
  rw [hcov]
  have hs12 : s1 ≠ s2 := fun h => by
    have : (0 : Fin 4) ∈ s2 := h ▸ by simp [s1]
    simp [s2] at this
  have hs13 : s1 ≠ s3 := fun h => by
    have : (0 : Fin 4) ∈ s3 := h ▸ by simp [s1]
    simp [s3] at this
  have hs23 : s2 ≠ s3 := fun h => by
    have : (2 : Fin 4) ∈ s3 := h ▸ by simp [s2]
    simp [s3] at this
  have hne : ({s1, s3} : Finset (Finset (Fin 4))) ≠ {s1, s2, s3} := fun h => by
    have h2m : s2 ∈ ({s1, s3} : Finset (Finset (Fin 4))) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2m
    rcases h2m with h21 | h23
    · exact hs12 h21.symm
    · exact hs23 h23
  have hc1 : ({s1, s3} : Finset (Finset (Fin 4))).card = 2 := Finset.card_pair hs13
  have hc2 : ({s1, s2, s3} : Finset (Finset (Fin 4))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hs12, hs13]), Finset.card_pair hs23]
  rw [Finset.sum_pair hne, hc1, hc2]
  norm_num

/-! ### 1. Hypothesis-Satisfiability Witnesses and Binder-Inhabitation Checks -/

theorem witness_two_block_cancellation :
    ∃ (a : ℕ) (l : ℕ) (b : ℕ) (t : ℕ) (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
      (_β : Equiv.Perm (Fin b)) (_π : Equiv.Perm (Fin t))
      (_ : IsSumIndecomposable α) (_ : IsSumIndecomposable lam) (_ : 2 ≤ l), True :=
  ⟨2, 4, 0, 4, perm21, perm2413, Equiv.refl (Fin 0), perm2413,
    perm21_indec, perm2413_indec, by omega, trivial⟩

theorem witness_smith_conjecture_35 :
    ∃ (a : ℕ) (l : ℕ) (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
      (_ : IsSumIndecomposable α) (_ : IsSumIndecomposable lam)
      (_ : permEZ α lam = 0) (m : ℕ) (n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n), True :=
  ⟨2, 4, perm21, perm2413,
    perm21_indec, perm2413_indec, permEZ_perm21_perm2413, 1, 2, by omega, by omega, trivial⟩

theorem witness_permEZ_power_polynomial :
    ∃ (a : ℕ) (l : ℕ) (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
      (_ : IsSumIndecomposable α) (_ : IsSumIndecomposable lam)
      (_ : 2 ≤ l) (m : ℕ) (n : ℕ) (_ : 1 ≤ m) (_ : m ≤ n), True :=
  ⟨2, 4, perm21, perm2413,
    perm21_indec, perm2413_indec, by omega, 1, 3, by omega, by omega, trivial⟩

theorem witness_smith_prop_32 :
    ∃ (l : ℕ) (lam : Equiv.Perm (Fin l))
      (_ : IsSumIndecomposable lam) (_ : 2 ≤ l)
      (m : ℕ) (n : ℕ) (_ : 1 ≤ m) (_ : m ≤ n), True :=
  ⟨2, perm21, perm21_indec, by omega, 1, 2, by omega, by omega, trivial⟩

theorem witness_position_avoidance_dual :
    ∃ (k n : ℕ) (_σ : Equiv.Perm (Fin k)) (_π : Equiv.Perm (Fin n)),
      True :=
  ⟨2, 4, perm21, perm2413, trivial⟩

theorem witness_isSumIndecomposable_iff_no_directSum :
    ∃ (n : ℕ) (_π : Equiv.Perm (Fin n)), True :=
  ⟨2, perm21, trivial⟩

/-! ### 2. Affirmative and Negative Definition Calibration Tests (14 tests for 7 defs) -/

theorem sanity_directSum_pos :
    directSum perm1 perm1 = Equiv.refl (Fin 2) := by
  ext i
  fin_cases i <;> decide

theorem sanity_directSum_neg :
    directSum perm1 perm1 ≠ perm21 := by
  intro h
  have hv := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
  revert hv
  decide

theorem sanity_permPow_pos :
    permPow perm1 2 = Equiv.refl (Fin 2) := by
  ext i
  fin_cases i <;> decide

theorem sanity_permPow_neg :
    permPow perm1 2 ≠ perm21 := by
  intro h
  have hv := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
  revert hv
  decide

theorem sanity_isSumIndecomposable_pos :
    IsSumIndecomposable perm21 :=
  perm21_indec

theorem sanity_isSumIndecomposable_neg :
    ¬ IsSumIndecomposable (Equiv.refl (Fin 2)) := by
  rintro ⟨_, h⟩
  obtain ⟨i, hi1, hi2⟩ := h 1 (by omega) (by omega)
  have : (Equiv.refl (Fin 2) i).1 = i.1 := rfl
  omega

theorem sanity_adjStep_pos :
    AdjStep perm21 0 1 := by
  refine ⟨by decide, Or.inr (by decide)⟩

theorem sanity_adjStep_neg :
    ¬ AdjStep perm2413 0 1 :=
  perm2413_no_adj 0 1

theorem sanity_isRightmostSupport_pos :
    IsRightmostSupport perm1 (Equiv.refl (Fin 2)) {1} := by
  refine ⟨⟨fun _ => 1, fun a b h => by fin_cases a; fin_cases b; simp at h,
    fun a b => by fin_cases a; fin_cases b; simp, ?_⟩, ?_⟩
  · intro x
    simp only [Finset.mem_singleton]
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · intro i j hij hi
    fin_cases i <;> fin_cases j <;> simp_all [AdjStep]

theorem sanity_isRightmostSupport_neg :
    ¬ IsRightmostSupport perm1 (Equiv.refl (Fin 2)) {0} := by
  rintro ⟨_, hadj⟩
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
    hadj 0 1 ⟨by decide, Or.inl (by decide)⟩ (by simp)
  simp at h1

theorem sanity_rightmostSupports_pos :
    ({(0 : Fin 4), 2} : Finset (Fin 4)) ∈ rightmostSupports perm21 perm2413 := by
  rw [rightmostSupports_perm21_perm2413]
  simp

theorem sanity_rightmostSupports_neg :
    ({(0 : Fin 4), 1} : Finset (Fin 4)) ∉ rightmostSupports perm21 perm2413 := by
  rw [rightmostSupports_perm21_perm2413]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : (1 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := h ▸ by simp
    simp at this
  · have : (0 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := h ▸ by simp
    simp at this
  · have : (0 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := h ▸ by simp
    simp at this

theorem sanity_permEZ_pos :
    permEZ perm21 perm2413 = 0 :=
  permEZ_perm21_perm2413

theorem sanity_permEZ_neg :
    permEZ perm1 perm1 ≠ 0 := by
  have h : permEZ perm1 perm1 = -1 := by
    unfold permEZ
    have hrs : rightmostSupports perm1 perm1 = {Finset.univ} := by
      ext S
      simp only [rightmostSupports, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨f, _, _, hsupp⟩, _⟩
        ext x
        simp only [Finset.mem_univ, iff_true]
        rw [hsupp x]
        refine ⟨0, ?_⟩
        fin_cases x
        have := (f 0).2
        ext; omega
      · rintro rfl
        exact ⟨⟨id, fun _ _ h => h, fun _ _ => Iff.rfl,
          fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => Finset.mem_univ x⟩⟩,
          fun _ _ _ _ => Finset.mem_univ _⟩
    rw [hrs]
    have hfilt : ({(Finset.univ : Finset (Fin 1))} : Finset (Finset (Fin 1))).powerset.filter
        (fun C => ∀ x : Fin 1, ∃ S ∈ C, x ∈ S) = {{Finset.univ}} := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hcov⟩
        obtain ⟨S, hSC, _⟩ := hcov 0
        have hSu : S = Finset.univ := Finset.mem_singleton.mp (hsub hSC)
        subst hSu
        ext T
        simp only [Finset.mem_singleton]
        exact ⟨fun h => Finset.mem_singleton.mp (hsub h), fun h => h ▸ hSC⟩
      · rintro rfl
        exact ⟨Finset.Subset.refl _, fun x => ⟨Finset.univ, by simp, Finset.mem_univ x⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.card_singleton]
    rfl
  omega

end SmithConjecture35.Sanity
