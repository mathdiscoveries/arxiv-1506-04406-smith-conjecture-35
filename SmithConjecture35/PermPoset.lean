/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import SmithConjecture35.Defs
public import SmithConjecture35.Abstract

/-!
# Permutation-Poset Bridge for `SmithConjecture35`

Connects the permutation-poset definitions (`directSum`, `permPow`, `IsSumIndecomposable`,
`AdjStep`, `IsRightmostSupport`, `permEZ`) to `SmithConjecture35.Abstract`, proving:
1. Congruence of `permEZ` under equal-size `Fin.cast` value agreement and exact equality of
   `permEZ` with `Abstract.EZ`.
2. Direct-sum characterization of `IsSumIndecomposable`.
3. Non-straddling of sum-indecomposable occurrences across direct-sum cuts.
4. Non-crossing of `AdjStep` across cuts adjacent to a nontrivial sum-indecomposable block.
5. Exact `Fits` decompositions for one-block, two-block, inner, and singleton (`|λ| = 1`) hosts.
-/

@[expose] public section

open scoped Classical

namespace SmithConjecture35

/-! ### 1. Basic `directSum` and `permPow` identities -/

lemma directSum_castAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (i : Fin m) :
    directSum σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  simp [directSum]

lemma directSum_natAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    directSum σ τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by
  simp [directSum]

lemma directSum_lt_iff {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (i : Fin (m + n)) :
    (directSum σ τ i).1 < m ↔ i.1 < m := by
  by_cases h : i.1 < m
  · have hi : i = Fin.castAdd n ⟨i.1, h⟩ := by ext; simp
    rw [hi, directSum_castAdd]
    simp [(σ ⟨i.1, h⟩).2, h]
  · have hi : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := by ext; simp; omega
    rw [hi, directSum_natAdd]
    simp

lemma directSum_ge_iff {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (i : Fin (m + n)) :
    m ≤ (directSum σ τ i).1 ↔ m ≤ i.1 := by
  have h := directSum_lt_iff σ τ i
  omega

lemma permPow_one_apply {n : ℕ} (i : Fin (1 * n)) :
    (permPow (Equiv.refl (Fin 1)) n i).1 = i.1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.1 < 1 * n
    · have hi : i = Fin.castAdd 1 ⟨i.1, h⟩ := by ext; simp
      rw [hi, permPow, directSum_castAdd]
      simpa using ih ⟨i.1, h⟩
    · have hi : i = Fin.natAdd (1 * n) ⟨0, by omega⟩ := by ext; simp; omega
      rw [hi]
      change (directSum (permPow (Equiv.refl (Fin 1)) n) (Equiv.refl (Fin 1))
        (Fin.natAdd (1 * n) ⟨0, by omega⟩)).1 = _
      rw [directSum_natAdd]
      simp

/-! ### 2. `IsSumIndecomposable` properties and direct-sum characterization -/

lemma isSumIndecomposable_zero_ne_zero {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSumIndecomposable π) (hn : 2 ≤ n) :
    (π ⟨0, by omega⟩).1 ≠ 0 := by
  obtain ⟨i, hi1, hi2⟩ := hπ.2 1 (by omega) (by omega)
  have hi0 : i = ⟨0, by omega⟩ := by ext; simp; omega
  rw [hi0] at hi2
  omega

lemma isSumIndecomposable_last_ne_last {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSumIndecomposable π) (hn : 2 ≤ n) :
    (π ⟨n - 1, by omega⟩).1 ≠ n - 1 := by
  obtain ⟨i, hi1, hi2⟩ := hπ.2 (n - 1) (by omega) (by omega)
  intro hlast
  have heq : π i = π ⟨n - 1, by omega⟩ := by
    ext
    have hlt := (π i).2
    omega
  have hi : i = ⟨n - 1, by omega⟩ := π.injective heq
  have : i.1 = n - 1 := congrArg Fin.val hi
  omega

lemma isSumIndecomposable_has_inversion {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSumIndecomposable π) (hn : 2 ≤ n) :
    ∃ a b : Fin n, a < b ∧ π b < π a := by
  have h0 : (π ⟨0, by omega⟩).1 ≠ 0 := isSumIndecomposable_zero_ne_zero hπ hn
  refine ⟨⟨0, by omega⟩, π.symm ⟨0, by omega⟩, ?_, ?_⟩
  · by_contra hle
    have hzero : π.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      ext
      simp only
      have := (π.symm ⟨0, by omega⟩).2
      change ¬ (0 < (π.symm ⟨0, by omega⟩).1) at hle
      omega
    have hval : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      calc
        π ⟨0, by omega⟩ = π (π.symm ⟨0, by omega⟩) := by rw [hzero]
        _ = ⟨0, by omega⟩ := π.apply_symm_apply _
    exact h0 (congrArg Fin.val hval)
  · simp only [Equiv.apply_symm_apply]
    change 0 < (π ⟨0, by omega⟩).1
    omega

theorem isSumIndecomposable_iff_no_directSum_aux {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSumIndecomposable π ↔
      0 < n ∧ ¬ ∃ (m k : ℕ) (h : m + k = n) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k)),
        0 < m ∧ 0 < k ∧ ∀ i : Fin (m + k), (π (Fin.cast h i)).1 = (directSum σ τ i).1 := by
  constructor
  · intro hπ
    refine ⟨hπ.1, ?_⟩
    rintro ⟨m, k, h, σ, τ, hm, hk, heq⟩
    obtain ⟨i, hi1, hi2⟩ := hπ.2 m hm (by omega)
    let j : Fin m := ⟨i.1, hi1⟩
    have hj : Fin.cast h (Fin.castAdd k j) = i := by ext; simp [j]
    have hval := heq (Fin.castAdd k j)
    rw [hj, directSum_castAdd] at hval
    have hlt := (σ j).2
    simp only [Fin.val_castAdd] at hval
    omega
  · rintro ⟨hn, hno⟩
    refine ⟨hn, ?_⟩
    intro r hr0 hrn
    by_contra hall
    push Not at hall
    let m := r
    let k := n - r
    have hmk : m + k = n := by omega
    let f : Fin m → Fin m := fun i =>
      ⟨(π (Fin.cast hmk (Fin.castAdd k i))).1, hall _ (by simp [m])⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hEq
      have hval : π (Fin.cast hmk (Fin.castAdd k i₁)) =
          π (Fin.cast hmk (Fin.castAdd k i₂)) := by
        ext
        simpa [f] using congrArg Fin.val hEq
      have hcast := π.injective hval
      ext
      simpa using congrArg Fin.val hcast
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    have hge : ∀ j : Fin k, m ≤ (π (Fin.cast hmk (Fin.natAdd m j))).1 := by
      intro j
      by_contra hlt
      push Not at hlt
      obtain ⟨i, hi⟩ := σ.surjective ⟨(π (Fin.cast hmk (Fin.natAdd m j))).1, hlt⟩
      have hEq : π (Fin.cast hmk (Fin.castAdd k i)) = π (Fin.cast hmk (Fin.natAdd m j)) := by
        ext
        simpa [σ, f] using congrArg Fin.val hi
      have hidx := congrArg Fin.val (π.injective hEq)
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hidx
      omega
    let g : Fin k → Fin k := fun j =>
      ⟨(π (Fin.cast hmk (Fin.natAdd m j))).1 - m, by
        have hlt := (π (Fin.cast hmk (Fin.natAdd m j))).2
        omega⟩
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ hEq
      have h1 := hge j₁
      have h2 := hge j₂
      have hv : (π (Fin.cast hmk (Fin.natAdd m j₁))).1 =
          (π (Fin.cast hmk (Fin.natAdd m j₂))).1 := by
        have hv' := congrArg Fin.val hEq
        simp only [g] at hv'
        omega
      have hidx := congrArg Fin.val (π.injective (Fin.ext hv))
      simp only [Fin.val_cast, Fin.val_natAdd] at hidx
      ext
      omega
    let τ : Equiv.Perm (Fin k) :=
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
    apply hno
    refine ⟨m, k, hmk, σ, τ, hr0, by omega, ?_⟩
    intro i
    by_cases hi : i.1 < m
    · have hcast : i = Fin.castAdd k ⟨i.1, hi⟩ := by ext; simp
      rw [hcast, directSum_castAdd]
      rfl
    · have hcast : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := by ext; simp; omega
      rw [hcast, directSum_natAdd]
      have hg0 := hge ⟨i.1 - m, by omega⟩
      simp only [Fin.val_natAdd, τ, Equiv.ofBijective_apply, g]
      omega

/-! ### 3. Bridge between `permEZ` and `Abstract.EZ` -/

/-- The `Abstract.Fam` of rightmost supports of `σ` in `π`. -/
noncomputable def permFam {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (π : Equiv.Perm (Fin n)) : Abstract.Fam (Fin n) where
  Idx := { S : Finset (Fin n) // S ∈ rightmostSupports σ π }
  fin := inferInstance
  pos S x := x ∈ S.1

lemma fits_permFam_iff {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n))
    (s : Fin n → Bool) :
    Abstract.Fits (permFam σ π) s ↔
      ∃ S : Finset (Fin n), IsRightmostSupport σ π S ∧ ∀ x ∈ S, s x = false := by
  constructor
  · rintro ⟨⟨S, hS⟩, hcov⟩
    exact ⟨S, (Finset.mem_filter.mp hS).2, hcov⟩
  · rintro ⟨S, hS, hcov⟩
    exact ⟨⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩⟩, hcov⟩

lemma fits_permFam_zero {n : ℕ} (σ : Equiv.Perm (Fin 0)) (π : Equiv.Perm (Fin n))
    (s : Fin n → Bool) :
    Abstract.Fits (permFam σ π) s := by
  rw [fits_permFam_iff]
  refine ⟨∅, ⟨⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩, ?_⟩, ?_⟩
  · intro x
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨a, _⟩
    exact Fin.elim0 a
  · intro _ _ _ h
    exact (Finset.notMem_empty _ h).elim
  · intro _ h
    exact (Finset.notMem_empty _ h).elim

lemma not_fits_permFam_of_gt {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n))
    (hgt : n < k) (s : Fin n → Bool) :
    ¬ Abstract.Fits (permFam σ π) s := by
  rw [fits_permFam_iff]
  rintro ⟨_, ⟨⟨f, hmono, _, _⟩, _⟩, _⟩
  have hinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact absurd hab (ne_of_lt (hmono a b hlt))
    · rfl
    · exact absurd hab.symm (ne_of_lt (hmono b a hlt))
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma ez_finset_cover_eq {n : ℕ} (E : Finset (Finset (Fin n))) :
    ∑ C ∈ E.powerset.filter (fun C => ∀ x : Fin n, ∃ S ∈ C, x ∈ S), (-1 : ℤ) ^ C.card =
      Abstract.alt (fun a : { S : Finset (Fin n) // S ∈ E } → Bool =>
        Abstract.ind (∀ x : Fin n, ∃ S, a S = true ∧ x ∈ S.1)) := by
  let toSet : ({ S : Finset (Fin n) // S ∈ E } → Bool) → Finset (Finset (Fin n)) :=
    fun a => (Finset.univ.filter (fun S : { S // S ∈ E } => a S = true)).image Subtype.val
  let ofSet : Finset (Finset (Fin n)) → ({ S : Finset (Fin n) // S ∈ E } → Bool) :=
    fun C S => decide (S.1 ∈ C)
  have hmem_toSet : ∀ a, toSet a ∈ E.powerset := by
    intro a
    rw [Finset.mem_powerset]
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨⟨S', hS'⟩, _, rfl⟩
    exact hS'
  have hmem_toSet_iff : ∀ (a : { S : Finset (Fin n) // S ∈ E } → Bool) (S : { S // S ∈ E }),
      S.1 ∈ toSet a ↔ a S = true := by
    intro a S
    simp only [toSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T, hT, hval⟩
      exact Subtype.ext hval ▸ hT
    · intro h
      exact ⟨S, h, rfl⟩
  have hcard_toSet : ∀ a, (toSet a).card =
      (Finset.univ.filter (fun S : { S // S ∈ E } => a S = true)).card := by
    intro a
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hprod_eq : ∀ a : { S : Finset (Fin n) // S ∈ E } → Bool,
      (∏ S : { S // S ∈ E }, Abstract.wt (a S)) = (-1 : ℤ) ^ (toSet a).card := by
    intro a
    rw [hcard_toSet]
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset { S // S ∈ E })
      (fun S => a S = true) (fun S => Abstract.wt (a S))
    have h1 : ∏ S ∈ Finset.univ.filter (fun S => a S = true), Abstract.wt (a S) =
        (-1 : ℤ) ^ (Finset.univ.filter (fun S => a S = true)).card := by
      calc
        _ = ∏ _S ∈ Finset.univ.filter (fun S => a S = true), (-1 : ℤ) :=
          Finset.prod_congr rfl fun S hS => by simp [Abstract.wt, (Finset.mem_filter.mp hS).2]
        _ = _ := Finset.prod_const _
    have h2 : ∏ S ∈ Finset.univ.filter (fun S => ¬a S = true), Abstract.wt (a S) = 1 := by
      apply Finset.prod_eq_one
      intro S hS
      have hne := (Finset.mem_filter.mp hS).2
      cases hs : a S <;> simp [Abstract.wt, hs] at hne ⊢
    rw [← hsplit, h1, h2, mul_one]
  have hcov_iff : ∀ a : { S : Finset (Fin n) // S ∈ E } → Bool,
      (∀ x : Fin n, ∃ S : { S // S ∈ E }, a S = true ∧ x ∈ S.1) ↔
        (∀ x : Fin n, ∃ S ∈ toSet a, x ∈ S) := by
    intro a
    constructor
    · intro h x
      obtain ⟨S, hSa, hxS⟩ := h x
      exact ⟨S.1, (hmem_toSet_iff a S).mpr hSa, hxS⟩
    · intro h x
      obtain ⟨S, hSm, hxS⟩ := h x
      rcases Finset.mem_image.mp hSm with ⟨S', hS', rfl⟩
      exact ⟨S', (Finset.mem_filter.mp hS').2, hxS⟩
  symm
  rw [Abstract.alt_eq_sum]
  let P : ({ S // S ∈ E } → Bool) → Prop :=
    fun a => ∀ x : Fin n, ∃ S : { S // S ∈ E }, a S = true ∧ x ∈ S.1
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ({ S // S ∈ E } → Bool))
    P (fun a => (∏ S, Abstract.wt (a S)) * Abstract.ind (P a))
  have hzero : ∑ a ∈ Finset.univ.filter (fun a => ¬P a),
      (∏ S, Abstract.wt (a S)) * Abstract.ind (P a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [Abstract.ind, (Finset.mem_filter.mp ha).2]
  have hbody : ∑ a : { S // S ∈ E } → Bool,
      (∏ S, Abstract.wt (a S)) * Abstract.ind (P a) =
      ∑ a ∈ Finset.univ.filter P, (∏ S, Abstract.wt (a S)) * Abstract.ind (P a) := by
    rw [← hsplit, hzero, add_zero]
  rw [show (∑ s : { S // S ∈ E } → Bool,
        (∏ v, Abstract.wt (s v)) * Abstract.ind (∀ x : Fin n, ∃ S, s S = true ∧ x ∈ S.1)) =
      ∑ a ∈ Finset.univ.filter P, (∏ S, Abstract.wt (a S)) * Abstract.ind (P a) from hbody]
  refine Finset.sum_bij (fun a _ => toSet a) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨hmem_toSet a, (hcov_iff a).mp (Finset.mem_filter.mp ha).2⟩
  · intro a₁ _ a₂ _ heq
    funext S
    have h1 : a₁ S = true ↔ a₂ S = true := by
      rw [← hmem_toSet_iff a₁ S, ← hmem_toSet_iff a₂ S, heq]
    cases h₁ : a₁ S <;> cases h₂ : a₂ S <;> simp [h₁, h₂] at h1 ⊢
  · intro C hC
    have hCsub : C ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hCcov := (Finset.mem_filter.mp hC).2
    have hto : toSet (ofSet C) = C := by
      ext S
      simp only [toSet, ofSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      exact ⟨fun ⟨T, hTC, hTS⟩ => hTS ▸ hTC, fun hSC => ⟨⟨S, hCsub hSC⟩, hSC, rfl⟩⟩
    exact ⟨ofSet C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcov_iff _).mpr (by rw [hto]; exact hCcov)⟩, hto⟩
  · intro a ha
    rw [hprod_eq a]
    simp [Abstract.ind, (Finset.mem_filter.mp ha).2]

lemma permEZ_eq_abstractEZ {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) :
    permEZ σ π = Abstract.EZ (permFam σ π) :=
  ez_finset_cover_eq (rightmostSupports σ π)

theorem position_avoidance_dual_aux {k n : ℕ}
    (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) :
    permEZ σ π =
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.filter
          (fun U => ∀ S ∈ rightmostSupports σ π, ¬ S ⊆ U),
        (-1 : ℤ) ^ (Finset.univ \ U).card := by
  rw [permEZ_eq_abstractEZ, Abstract.dual]
  rw [Abstract.alt_eq_sum]
  let toU : (Fin n → Bool) → Finset (Fin n) := fun s => Finset.univ.filter (fun x => s x = false)
  let ofU : Finset (Fin n) → (Fin n → Bool) := fun U x => !decide (x ∈ U)
  have hcompl : ∀ s : Fin n → Bool,
      Finset.univ \ toU s = Finset.univ.filter (fun x => s x = true) := by
    intro s
    ext x
    simp only [toU, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
    cases hs : s x <;> simp
  have hprod : ∀ s : Fin n → Bool,
      (∏ x : Fin n, Abstract.wt (s x)) = (-1 : ℤ) ^ (Finset.univ \ toU s).card := by
    intro s
    rw [hcompl]
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
      (fun x => s x = true) (fun x => Abstract.wt (s x))
    have h1 : ∏ x ∈ Finset.univ.filter (fun x => s x = true), Abstract.wt (s x) =
        (-1 : ℤ) ^ (Finset.univ.filter (fun x => s x = true)).card := by
      calc
        _ = ∏ _x ∈ Finset.univ.filter (fun x => s x = true), (-1 : ℤ) := by
          apply Finset.prod_congr rfl
          intro x hx
          simp [Abstract.wt, (Finset.mem_filter.mp hx).2]
        _ = _ := Finset.prod_const _
    have h2 : ∏ x ∈ Finset.univ.filter (fun x => ¬s x = true), Abstract.wt (s x) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      cases hs : s x <;> simp [Abstract.wt, hs] at hne ⊢
    rw [← hsplit, h1, h2, mul_one]
  have havoid : ∀ s : Fin n → Bool,
      ¬Abstract.Fits (permFam σ π) s ↔
        ∀ S ∈ rightmostSupports σ π, ¬ S ⊆ toU s := by
    intro s
    rw [fits_permFam_iff]
    constructor
    · intro h S hS hsub
      exact h ⟨S, (Finset.mem_filter.mp hS).2,
        fun x hx => (Finset.mem_filter.mp (hsub hx)).2⟩
    · rintro h ⟨S, hS, hcov⟩
      apply h S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcov x hx⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun s => ¬Abstract.Fits (permFam σ π) s)]
  have hzero : ∑ s ∈ Finset.univ.filter (fun s => ¬¬Abstract.Fits (permFam σ π) s),
      (∏ x, Abstract.wt (s x)) * Abstract.ind (¬Abstract.Fits (permFam σ π) s) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hfit := (Finset.mem_filter.mp hs).2
    simp [Abstract.ind, not_not.mp hfit]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun s _ => toU s) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
       (havoid s).mp (Finset.mem_filter.mp hs).2⟩
  · intro s₁ _ s₂ _ heq
    funext x
    have hm : x ∈ toU s₁ ↔ x ∈ toU s₂ := by rw [heq]
    simp only [toU, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    cases h₁ : s₁ x <;> cases h₂ : s₂ x <;> simp [h₁, h₂] at hm ⊢
  · intro U hU
    have hto : toU (ofU U) = U := by
      ext x
      simp [toU, ofU]
    refine ⟨ofU U, ?_, hto⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (havoid (ofU U)).mpr ?_⟩
    rw [hto]
    exact (Finset.mem_filter.mp hU).2
  · intro s hs
    have hna := (Finset.mem_filter.mp hs).2
    rw [hprod s]
    simp [Abstract.ind, hna]

/-! ### 4. Equal-size `Fin.cast` congruence and base cases of `permEZ` -/

lemma permEZ_congr {k₁ k₂ n₁ n₂ : ℕ}
    {σ₁ : Equiv.Perm (Fin k₁)} {σ₂ : Equiv.Perm (Fin k₂)}
    {π₁ : Equiv.Perm (Fin n₁)} {π₂ : Equiv.Perm (Fin n₂)}
    (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hσ : ∀ a : Fin k₁, (σ₁ a).1 = (σ₂ (Fin.cast hk a)).1)
    (hπ : ∀ x : Fin n₁, (π₁ x).1 = (π₂ (Fin.cast hn x)).1) :
    permEZ σ₁ π₁ = permEZ σ₂ π₂ := by
  subst hk
  subst hn
  have hσ' : σ₁ = σ₂ := by ext a; exact hσ a
  have hπ' : π₁ = π₂ := by ext x; exact hπ x
  rw [hσ', hπ']

lemma permEZ_of_gt {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n))
    (hpos : 0 < n) (hgt : n < k) :
    permEZ σ π = 0 := by
  rw [permEZ_eq_abstractEZ, Abstract.dual]
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have h1 : (fun s : Fin n → Bool => Abstract.ind (¬Abstract.Fits (permFam σ π) s)) =
      fun _ => (1 : ℤ) := by
    funext s
    simp [Abstract.ind, not_fits_permFam_of_gt σ π hgt s]
  rw [h1, Abstract.alt_const]

lemma permEZ_zero_host {k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (π : Equiv.Perm (Fin 0)) :
    permEZ σ π = 1 := by
  rw [permEZ_eq_abstractEZ, Abstract.dual]
  have h1 : (fun s : Fin 0 → Bool => Abstract.ind (¬Abstract.Fits (permFam σ π) s)) =
      fun _ => (1 : ℤ) := by
    funext s
    simp [Abstract.ind, not_fits_permFam_of_gt σ π hk s]
  rw [h1]
  rw [Abstract.alt_eq_sum]
  have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext x
    exact Fin.elim0 x
  rw [huniv]
  simp

lemma permEZ_zero_pattern {n : ℕ} (σ : Equiv.Perm (Fin 0)) (π : Equiv.Perm (Fin n)) :
    permEZ σ π = 0 := by
  rw [permEZ_eq_abstractEZ, Abstract.dual]
  have h0 : (fun s : Fin n → Bool => Abstract.ind (¬Abstract.Fits (permFam σ π) s)) =
      fun _ => (0 : ℤ) := by
    funext s
    simp [Abstract.ind, fits_permFam_zero σ π s]
  rw [h0]
  simp [Abstract.alt]

lemma permEZ_self {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    permEZ π π = -1 := by
  rw [permEZ_eq_abstractEZ, Abstract.dual]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfit : ∀ s : Fin n → Bool, Abstract.Fits (permFam π π) s ↔ Abstract.full s := by
    intro s
    rw [fits_permFam_iff]
    constructor
    · rintro ⟨S, ⟨⟨f, hmono, _, hsupp⟩, _⟩, hcov⟩ x
      have hinj : Function.Injective f := by
        intro a b hab
        rcases lt_trichotomy a b with h | rfl | h
        · exact absurd hab (ne_of_lt (hmono a b h))
        · rfl
        · exact absurd hab.symm (ne_of_lt (hmono b a h))
      have hsurj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2
      obtain ⟨a, rfl⟩ := hsurj x
      exact hcov (f a) ((hsupp (f a)).mpr ⟨a, rfl⟩)
    · intro hfull
      refine ⟨Finset.univ, ⟨⟨id, fun _ _ h => h, fun _ _ => Iff.rfl, fun x => by simp⟩,
        fun _ _ _ _ => Finset.mem_univ _⟩, fun x _ => hfull x⟩
  have hcompl : (fun s : Fin n → Bool => Abstract.ind (¬Abstract.Fits (permFam π π) s)) =
      fun s => 1 - Abstract.ind (Abstract.full s) := by
    funext s
    rw [hfit s]
    by_cases hf : Abstract.full s <;> simp [Abstract.ind, hf]
  rw [hcompl, Abstract.alt_sub, Abstract.alt_const, Abstract.alt_full]
  ring

/-! ### 5. Suffix monotonicity and non-straddling of sum-indecomposable occurrences -/

lemma fits_directSum_right {k₁ k₂ n : ℕ}
    (σ₁ : Equiv.Perm (Fin k₁)) (σ₂ : Equiv.Perm (Fin k₂))
    (π : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    Abstract.Fits (permFam (directSum σ₁ σ₂) π) s → Abstract.Fits (permFam σ₂ π) s := by
  rw [fits_permFam_iff, fits_permFam_iff]
  rintro ⟨S, ⟨⟨f, hmono, hord, hsupp⟩, hadj⟩, hcov⟩
  let f₂ : Fin k₂ → Fin n := fun b => f (Fin.natAdd k₁ b)
  let S₂ : Finset (Fin n) := Finset.univ.image f₂
  refine ⟨S₂, ⟨⟨f₂, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b hab
    exact hmono _ _ (by simp only [Fin.lt_def, Fin.val_natAdd]; exact Nat.add_lt_add_left hab k₁)
  · intro a b
    have h1 := hord (Fin.natAdd k₁ a) (Fin.natAdd k₁ b)
    rw [directSum_natAdd, directSum_natAdd] at h1
    simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h1
  · intro x
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
  · intro i j hij hi
    rcases Finset.mem_image.mp hi with ⟨b, _, rfl⟩
    have hiS : f (Fin.natAdd k₁ b) ∈ S := (hsupp _).mpr ⟨Fin.natAdd k₁ b, rfl⟩
    have hjS : j ∈ S := hadj _ _ hij hiS
    obtain ⟨c, rfl⟩ := (hsupp j).mp hjS
    have hlt : f (Fin.natAdd k₁ b) < f c := by
      have hstep : (f (Fin.natAdd k₁ b)).1 + 1 = (f c).1 := hij.1
      change (f (Fin.natAdd k₁ b)).1 < (f c).1
      omega
    have hbc : Fin.natAdd k₁ b < c := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · rw [heq] at hlt; exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hmono _ _ hgt)
    have hck : k₁ ≤ c.1 := by
      have : k₁ + b.1 < c.1 := hbc
      omega
    refine Finset.mem_image.mpr ⟨⟨c.1 - k₁, by omega⟩, Finset.mem_univ _, ?_⟩
    change f (Fin.natAdd k₁ ⟨c.1 - k₁, _⟩) = f c
    congr 1
    ext
    simp only [Fin.val_natAdd]
    omega
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    exact hcov _ ((hsupp _).mpr ⟨Fin.natAdd k₁ b, rfl⟩)

/-- An occurrence of a sum-indecomposable pattern in a direct sum cannot straddle the cut. -/
lemma occ_indec_in_directSum {k m n : ℕ}
    {σ : Equiv.Perm (Fin k)} (hσ : IsSumIndecomposable σ)
    {π₁ : Equiv.Perm (Fin m)} {π₂ : Equiv.Perm (Fin n)}
    {f : Fin k → Fin (m + n)}
    (hmono : ∀ a b : Fin k, a < b → f a < f b)
    (hord : ∀ a b : Fin k, σ a < σ b ↔ directSum π₁ π₂ (f a) < directSum π₁ π₂ (f b)) :
    (∀ a : Fin k, (f a).1 < m) ∨ (∀ a : Fin k, m ≤ (f a).1) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨b₀, hb₀⟩, ⟨a₀, ha₀⟩⟩
  let Sleft : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => (f a).1 < m)
  let r := Sleft.card
  have hr_mem : ∀ a : Fin k, a ∈ Sleft ↔ a.1 < r := by
    have hdown : ∀ a b : Fin k, a < b → b ∈ Sleft → a ∈ Sleft := by
      intro a b hab hb
      simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact lt_trans (hmono a b hab) hb
    have hcard_lt : ∀ x : Fin k, x ∉ Sleft → r ≤ x.1 := by
      intro x hx
      have hsub : Sleft ⊆ Finset.univ.filter (fun a : Fin k => a.1 < x.1) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · exact hx (Fin.ext heq ▸ ha)
        · exact hx (hdown x a hgt ha)
      have hle := Finset.card_le_card hsub
      have hcf : (Finset.univ.filter (fun a : Fin k => a.1 < x.1)).card = x.1 := by
        have hbij : (Finset.univ.filter (fun a : Fin k => a.1 < x.1)).card =
            (Finset.univ : Finset (Fin x.1)).card := by
          refine Finset.card_bij (fun a ha => ⟨a.1, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h; ext; simpa using congrArg Fin.val h
          · intro y _
            exact ⟨⟨y.1, lt_trans y.2 x.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, by ext; rfl⟩
        simpa using hbij
      omega
    intro a
    constructor
    · intro ha
      by_contra hge
      have hsub : Finset.univ.filter (fun x : Fin k => x.1 ≤ a.1) ⊆ Sleft := by
        intro x hx
        have hle : x.1 ≤ a.1 := (Finset.mem_filter.mp hx).2
        rcases eq_or_lt_of_le hle with heq | hlt
        · rwa [Fin.ext heq]
        · exact hdown x a hlt ha
      have hle := Finset.card_le_card hsub
      have hcf : (Finset.univ.filter (fun x : Fin k => x.1 ≤ a.1)).card = a.1 + 1 := by
        have hbij : (Finset.univ.filter (fun x : Fin k => x.1 ≤ a.1)).card =
            (Finset.univ : Finset (Fin (a.1 + 1))).card := by
          refine Finset.card_bij (fun x hx => ⟨x.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2⟩)
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; ext; simpa using congrArg Fin.val h
          · intro y _
            exact ⟨⟨y.1, by have := y.2; have := a.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp y.2⟩, by ext; rfl⟩
        simpa using hbij
      omega
    · intro hlt
      by_contra hnot
      have := hcard_lt a hnot
      omega
  have hr0 : 0 < r := by
    have : a₀ ∈ Sleft := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩
    have := (hr_mem a₀).mp this
    omega
  have hrk : r < k := by
    have : b₀ ∉ Sleft := by
      simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have : ¬ (b₀.1 < r) := fun h => this ((hr_mem b₀).mpr h)
    have := b₀.2
    omega
  obtain ⟨i, hir, hσi⟩ := hσ.2 r hr0 hrk
  have hex_j : ∃ j : Fin k, r ≤ j.1 ∧ (σ j).1 < r := by
    by_contra hno
    push Not at hno
    let T1 := Finset.univ.filter (fun j : Fin k => (σ j).1 < r)
    have hT1_card : T1.card = r := by
      have hbij : T1.card = (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun j hj => ⟨(σ j).1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h
          exact σ.injective (Fin.ext (by simpa using congrArg Fin.val h))
        · intro y _
          refine ⟨σ.symm ⟨y.1, lt_trans y.2 hrk⟩, ?_, ?_⟩
          · simp [T1]
          · ext; simp
      simpa using hbij
    have hT1_sub : T1 ⊆ Sleft.erase i := by
      intro j hj
      have hσj : (σ j).1 < r := (Finset.mem_filter.mp hj).2
      have hjlt : j.1 < r := by
        by_contra hge
        exact absurd hσj (not_lt.mpr (hno j (not_lt.mp hge)))
      have hjne : j ≠ i := by
        intro heq
        subst heq
        omega
      exact Finset.mem_erase.mpr ⟨hjne, (hr_mem j).mpr hjlt⟩
    have hiS : i ∈ Sleft := (hr_mem i).mpr hir
    have hlt_card : T1.card ≤ r - 1 := by
      have h1 := Finset.card_le_card hT1_sub
      rw [Finset.card_erase_of_mem hiS] at h1
      exact h1
    omega
  obtain ⟨j, hjr, hσj⟩ := hex_j
  have hσlt : σ j < σ i := Fin.lt_def.mpr (lt_of_lt_of_le hσj hσi)
  have hflt : directSum π₁ π₂ (f j) < directSum π₁ π₂ (f i) := (hord j i).mp hσlt
  have hfi_lt : (f i).1 < m := (Finset.mem_filter.mp ((hr_mem i).mpr hir)).2
  have hfj_ge : m ≤ (f j).1 := by
    by_contra hlt
    have : j ∈ Sleft := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
    have := (hr_mem j).mp this
    omega
  have hdi : (directSum π₁ π₂ (f i)).1 < m := (directSum_lt_iff π₁ π₂ (f i)).mpr hfi_lt
  have hdj : m ≤ (directSum π₁ π₂ (f j)).1 := (directSum_ge_iff π₁ π₂ (f j)).mpr hfj_ge
  have : (directSum π₁ π₂ (f j)).1 < (directSum π₁ π₂ (f i)).1 := hflt
  omega

/-! ### 6. Non-crossing of `AdjStep` across direct-sum cuts -/

lemma adjStep_directSum_left {m n : ℕ} (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n))
    (i j : Fin m) :
    AdjStep (directSum π₁ π₂) (Fin.castAdd n i) (Fin.castAdd n j) ↔ AdjStep π₁ i j := by
  simp [AdjStep, directSum_castAdd]

lemma adjStep_directSum_right {m n : ℕ} (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    AdjStep (directSum π₁ π₂) (Fin.natAdd m i) (Fin.natAdd m j) ↔ AdjStep π₂ i j := by
  simp only [AdjStep, directSum_natAdd, Fin.val_natAdd]
  omega

lemma no_adjStep_cross_of_left_indec {m n : ℕ} {π₁ : Equiv.Perm (Fin m)}
    (hπ₁ : IsSumIndecomposable π₁) (hm : 2 ≤ m) (π₂ : Equiv.Perm (Fin n))
    (x y : Fin (m + n)) (hxy : AdjStep (directSum π₁ π₂) x y) :
    x.1 < m ↔ y.1 < m := by
  rcases hxy with ⟨hpos, hval⟩
  constructor
  · intro hx
    by_contra hy
    have hmlt : m - 1 < m := by omega
    have hn0 : 0 < n := by have := y.2; omega
    have hdx : directSum π₁ π₂ x = Fin.castAdd n (π₁ ⟨m - 1, hmlt⟩) := by
      have hxm : x = Fin.castAdd n ⟨m - 1, hmlt⟩ := by ext; simp; omega
      rw [hxm, directSum_castAdd]
    have hdy : directSum π₁ π₂ y = Fin.natAdd m (π₂ ⟨0, hn0⟩) := by
      have hym : y = Fin.natAdd m ⟨0, hn0⟩ := by ext; simp; omega
      rw [hym, directSum_natAdd]
    rw [hdx, hdy] at hval
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := (π₁ ⟨m - 1, hmlt⟩).2
    have hlast := isSumIndecomposable_last_ne_last hπ₁ hm
    omega
  · intro hy
    omega

lemma no_adjStep_cross_of_right_indec {m n : ℕ} (π₁ : Equiv.Perm (Fin m))
    {π₂ : Equiv.Perm (Fin n)} (hπ₂ : IsSumIndecomposable π₂) (hn : 2 ≤ n)
    (x y : Fin (m + n)) (hxy : AdjStep (directSum π₁ π₂) x y) :
    x.1 < m ↔ y.1 < m := by
  rcases hxy with ⟨hpos, hval⟩
  constructor
  · intro hx
    by_contra hy
    have hmlt : m - 1 < m := by omega
    have hn0 : 0 < n := by omega
    have hdx : directSum π₁ π₂ x = Fin.castAdd n (π₁ ⟨m - 1, hmlt⟩) := by
      have hxm : x = Fin.castAdd n ⟨m - 1, hmlt⟩ := by ext; simp; omega
      rw [hxm, directSum_castAdd]
    have hdy : directSum π₁ π₂ y = Fin.natAdd m (π₂ ⟨0, hn0⟩) := by
      have hym : y = Fin.natAdd m ⟨0, hn0⟩ := by ext; simp; omega
      rw [hym, directSum_natAdd]
    rw [hdx, hdy] at hval
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := (π₁ ⟨m - 1, hmlt⟩).2
    have hzero := isSumIndecomposable_zero_ne_zero hπ₂ hn
    omega
  · intro hy
    omega

/-! ### 7. Building rightmost supports across a non-crossing direct-sum cut -/

lemma rightmost_embed_left {k m n : ℕ} {σ : Equiv.Perm (Fin k)}
    {π₁ : Equiv.Perm (Fin m)} {π₂ : Equiv.Perm (Fin n)}
    (hnc : ∀ x y : Fin (m + n), AdjStep (directSum π₁ π₂) x y → (x.1 < m ↔ y.1 < m))
    {S : Finset (Fin m)} (hS : IsRightmostSupport σ π₁ S) :
    IsRightmostSupport σ (directSum π₁ π₂)
      (S.map ⟨Fin.castAdd n, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) := by
  rcases hS with ⟨⟨f, hmono, hord, hsupp⟩, hadj⟩
  refine ⟨⟨fun a => Fin.castAdd n (f a), ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    exact hmono a b hab
  · intro a b
    rw [directSum_castAdd, directSum_castAdd]
    exact hord a b
  · intro x
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨a, rfl⟩ := (hsupp i).mp hi
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, (hsupp (f a)).mpr ⟨a, rfl⟩, rfl⟩
  · intro x y hxy hx
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hy : y.1 < m := (hnc _ _ hxy).mp i.2
    have hyc : y = Fin.castAdd n ⟨y.1, hy⟩ := by ext; simp
    rw [hyc] at hxy ⊢
    have hxy' := (adjStep_directSum_left π₁ π₂ i ⟨y.1, hy⟩).mp hxy
    exact Finset.mem_map.mpr ⟨⟨y.1, hy⟩, hadj i ⟨y.1, hy⟩ hxy' hi, rfl⟩

lemma rightmost_embed_right {k m n : ℕ} {σ : Equiv.Perm (Fin k)}
    {π₁ : Equiv.Perm (Fin m)} {π₂ : Equiv.Perm (Fin n)}
    (hnc : ∀ x y : Fin (m + n), AdjStep (directSum π₁ π₂) x y → (x.1 < m ↔ y.1 < m))
    {S : Finset (Fin n)} (hS : IsRightmostSupport σ π₂ S) :
    IsRightmostSupport σ (directSum π₁ π₂)
      (S.map ⟨Fin.natAdd m, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) := by
  rcases hS with ⟨⟨f, hmono, hord, hsupp⟩, hadj⟩
  refine ⟨⟨fun a => Fin.natAdd m (f a), ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    simp only [Fin.lt_def, Fin.val_natAdd]
    exact Nat.add_lt_add_left (hmono a b hab) m
  · intro a b
    rw [directSum_natAdd, directSum_natAdd]
    simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using hord a b
  · intro x
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨a, rfl⟩ := (hsupp j).mp hj
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, (hsupp (f a)).mpr ⟨a, rfl⟩, rfl⟩
  · intro x y hxy hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hy : ¬ y.1 < m := fun h => by
      have hlt := (hnc _ _ hxy).mpr h
      change (Fin.natAdd m j).1 < m at hlt
      simp only [Fin.val_natAdd] at hlt
      omega
    have hyn : y = Fin.natAdd m ⟨y.1 - m, by omega⟩ := by ext; simp; omega
    rw [hyn] at hxy ⊢
    have hxy' := (adjStep_directSum_right π₁ π₂ j ⟨y.1 - m, by omega⟩).mp hxy
    exact Finset.mem_map.mpr ⟨⟨y.1 - m, by omega⟩, hadj j _ hxy' hj, rfl⟩

lemma rightmost_concat {k₁ k₂ m n : ℕ}
    {σ₁ : Equiv.Perm (Fin k₁)} {σ₂ : Equiv.Perm (Fin k₂)}
    {π₁ : Equiv.Perm (Fin m)} {π₂ : Equiv.Perm (Fin n)}
    (hnc : ∀ x y : Fin (m + n), AdjStep (directSum π₁ π₂) x y → (x.1 < m ↔ y.1 < m))
    {S₁ : Finset (Fin m)} {S₂ : Finset (Fin n)}
    (hS₁ : IsRightmostSupport σ₁ π₁ S₁) (hS₂ : IsRightmostSupport σ₂ π₂ S₂) :
    IsRightmostSupport (directSum σ₁ σ₂) (directSum π₁ π₂)
      (S₁.map ⟨Fin.castAdd n, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
       S₂.map ⟨Fin.natAdd m, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) := by
  rcases hS₁ with ⟨⟨f₁, hm₁, ho₁, hs₁⟩, ha₁⟩
  rcases hS₂ with ⟨⟨f₂, hm₂, ho₂, hs₂⟩, ha₂⟩
  let f : Fin (k₁ + k₂) → Fin (m + n) :=
    fun c => finSumFinEquiv (Sum.map f₁ f₂ (finSumFinEquiv.symm c))
  have hf_left : ∀ a : Fin k₁, f (Fin.castAdd k₂ a) = Fin.castAdd n (f₁ a) := by
    intro a; simp [f]
  have hf_right : ∀ b : Fin k₂, f (Fin.natAdd k₁ b) = Fin.natAdd m (f₂ b) := by
    intro b; simp [f]
  refine ⟨⟨f, ?_, ?_, ?_⟩, ?_⟩
  · intro c₁ c₂ hlt
    by_cases h1 : c₁.1 < k₁ <;> by_cases h2 : c₂.1 < k₁
    · have e1 : c₁ = Fin.castAdd k₂ ⟨c₁.1, h1⟩ := by ext; simp
      have e2 : c₂ = Fin.castAdd k₂ ⟨c₂.1, h2⟩ := by ext; simp
      rw [e1, e2, hf_left, hf_left]
      exact hm₁ ⟨c₁.1, h1⟩ ⟨c₂.1, h2⟩ hlt
    · have e1 : c₁ = Fin.castAdd k₂ ⟨c₁.1, h1⟩ := by ext; simp
      have e2 : c₂ = Fin.natAdd k₁ ⟨c₂.1 - k₁, by omega⟩ := by ext; simp; omega
      rw [e1, e2, hf_left, hf_right]
      change (f₁ ⟨c₁.1, h1⟩).1 < m + (f₂ ⟨c₂.1 - k₁, _⟩).1
      omega
    · have : c₁.1 < c₂.1 := hlt
      omega
    · have e1 : c₁ = Fin.natAdd k₁ ⟨c₁.1 - k₁, by omega⟩ := by ext; simp; omega
      have e2 : c₂ = Fin.natAdd k₁ ⟨c₂.1 - k₁, by omega⟩ := by ext; simp; omega
      rw [e1, e2, hf_right, hf_right]
      have hlt' : (⟨c₁.1 - k₁, by omega⟩ : Fin k₂) < ⟨c₂.1 - k₁, by omega⟩ := by
        change c₁.1 - k₁ < c₂.1 - k₁
        have : c₁.1 < c₂.1 := hlt
        omega
      change m + (f₂ _).1 < m + (f₂ _).1
      exact Nat.add_lt_add_left (hm₂ _ _ hlt') m
  · intro c₁ c₂
    by_cases h1 : c₁.1 < k₁ <;> by_cases h2 : c₂.1 < k₁
    · have e1 : c₁ = Fin.castAdd k₂ ⟨c₁.1, h1⟩ := by ext; simp
      have e2 : c₂ = Fin.castAdd k₂ ⟨c₂.1, h2⟩ := by ext; simp
      rw [e1, e2, directSum_castAdd, directSum_castAdd, hf_left, hf_left,
        directSum_castAdd, directSum_castAdd]
      exact ho₁ _ _
    · have e1 : c₁ = Fin.castAdd k₂ ⟨c₁.1, h1⟩ := by ext; simp
      have e2 : c₂ = Fin.natAdd k₁ ⟨c₂.1 - k₁, by omega⟩ := by ext; simp; omega
      rw [e1, e2, directSum_castAdd, directSum_natAdd, hf_left, hf_right,
        directSum_castAdd, directSum_natAdd]
      have hl1 : (Fin.castAdd k₂ (σ₁ ⟨c₁.1, h1⟩) : Fin (k₁ + k₂)) <
          Fin.natAdd k₁ (σ₂ ⟨c₂.1 - k₁, by omega⟩) := by
        change (σ₁ ⟨c₁.1, h1⟩).1 < k₁ + (σ₂ _).1; omega
      have hl2 : (Fin.castAdd n (π₁ (f₁ ⟨c₁.1, h1⟩)) : Fin (m + n)) <
          Fin.natAdd m (π₂ (f₂ ⟨c₂.1 - k₁, by omega⟩)) := by
        change (π₁ _).1 < m + (π₂ _).1; omega
      simp [hl1, hl2]
    · have e1 : c₁ = Fin.natAdd k₁ ⟨c₁.1 - k₁, by omega⟩ := by ext; simp; omega
      have e2 : c₂ = Fin.castAdd k₂ ⟨c₂.1, h2⟩ := by ext; simp
      rw [e1, e2, directSum_natAdd, directSum_castAdd, hf_right, hf_left,
        directSum_natAdd, directSum_castAdd]
      have hl1 : ¬ ((Fin.natAdd k₁ (σ₂ ⟨c₁.1 - k₁, by omega⟩) : Fin (k₁ + k₂)) <
          Fin.castAdd k₂ (σ₁ ⟨c₂.1, h2⟩)) := by
        change ¬ (k₁ + (σ₂ _).1 < (σ₁ _).1); omega
      have hl2 : ¬ ((Fin.natAdd m (π₂ (f₂ ⟨c₁.1 - k₁, by omega⟩)) : Fin (m + n)) <
          Fin.castAdd n (π₁ (f₁ ⟨c₂.1, h2⟩))) := by
        change ¬ (m + (π₂ _).1 < (π₁ _).1); omega
      simp [hl1, hl2]
    · have e1 : c₁ = Fin.natAdd k₁ ⟨c₁.1 - k₁, by omega⟩ := by ext; simp; omega
      have e2 : c₂ = Fin.natAdd k₁ ⟨c₂.1 - k₁, by omega⟩ := by ext; simp; omega
      rw [e1, e2, directSum_natAdd, directSum_natAdd, hf_right, hf_right,
        directSum_natAdd, directSum_natAdd]
      simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using ho₂ _ _
  · intro x
    simp only [Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · obtain ⟨a, rfl⟩ := (hs₁ i).mp hi
        exact ⟨Fin.castAdd k₂ a, hf_left a⟩
      · obtain ⟨b, rfl⟩ := (hs₂ j).mp hj
        exact ⟨Fin.natAdd k₁ b, hf_right b⟩
    · rintro ⟨c, rfl⟩
      by_cases hc : c.1 < k₁
      · have ec : c = Fin.castAdd k₂ ⟨c.1, hc⟩ := by ext; simp
        rw [ec, hf_left]
        exact Or.inl ⟨f₁ ⟨c.1, hc⟩, (hs₁ _).mpr ⟨_, rfl⟩, rfl⟩
      · have ec : c = Fin.natAdd k₁ ⟨c.1 - k₁, by omega⟩ := by ext; simp; omega
        rw [ec, hf_right]
        exact Or.inr ⟨f₂ ⟨c.1 - k₁, by omega⟩, (hs₂ _).mpr ⟨_, rfl⟩, rfl⟩
  · intro x y hxy hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · rcases Finset.mem_map.mp hxL with ⟨i, hi, rfl⟩
      have hy : y.1 < m := (hnc _ _ hxy).mp i.2
      have hyc : y = Fin.castAdd n ⟨y.1, hy⟩ := by ext; simp
      rw [hyc] at hxy ⊢
      have hxy' := (adjStep_directSum_left π₁ π₂ i ⟨y.1, hy⟩).mp hxy
      exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨⟨y.1, hy⟩, ha₁ i _ hxy' hi, rfl⟩)
    · rcases Finset.mem_map.mp hxR with ⟨j, hj, rfl⟩
      have hy : ¬ y.1 < m := fun h => by
        have hlt := (hnc _ _ hxy).mpr h
        change (Fin.natAdd m j).1 < m at hlt
        simp only [Fin.val_natAdd] at hlt
        omega
      have hyn : y = Fin.natAdd m ⟨y.1 - m, by omega⟩ := by ext; simp; omega
      rw [hyn] at hxy ⊢
      have hxy' := (adjStep_directSum_right π₁ π₂ j ⟨y.1 - m, by omega⟩).mp hxy
      exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨⟨y.1 - m, by omega⟩, ha₂ j _ hxy' hj, rfl⟩)

lemma rightmost_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsRightmostSupport π π Finset.univ :=
  ⟨⟨id, fun _ _ h => h, fun _ _ => Iff.rfl, fun _ => by simp⟩,
   fun _ _ _ _ => Finset.mem_univ _⟩

/-! ### 8. Helper: restricting a rightmost support from a direct sum to a summand -/

lemma restrict_rightmost_left {k m n : ℕ}
    {σ : Equiv.Perm (Fin k)} {π₁ : Equiv.Perm (Fin m)} {π₂ : Equiv.Perm (Fin n)}
    {S : Finset (Fin (m + n))} (hadj : ∀ x y, AdjStep (directSum π₁ π₂) x y → x ∈ S → y ∈ S)
    {f : Fin k → Fin (m + n)}
    (hmono : ∀ a b, a < b → f a < f b)
    (hord : ∀ a b, σ a < σ b ↔ directSum π₁ π₂ (f a) < directSum π₁ π₂ (f b))
    (hsupp_left : ∀ x : Fin (m + n), x.1 < m → (x ∈ S ↔ ∃ a : Fin k, f a = x))
    (hfl : ∀ a : Fin k, (f a).1 < m) :
    IsRightmostSupport σ π₁ (Finset.univ.image (fun a : Fin k => (⟨(f a).1, hfl a⟩ : Fin m))) := by
  let g : Fin k → Fin m := fun a => ⟨(f a).1, hfl a⟩
  have hfg : ∀ a, f a = Fin.castAdd n (g a) := fun a => by ext; rfl
  refine ⟨⟨g, ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    exact hmono a b hab
  · intro a b
    have h := hord a b
    rw [hfg a, hfg b, directSum_castAdd, directSum_castAdd] at h
    exact h
  · intro x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  · intro i j hij hi
    rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
    have hiS : Fin.castAdd n (g a) ∈ S := (hsupp_left _ (g a).2).mpr ⟨a, hfg a⟩
    have hjS : Fin.castAdd n j ∈ S :=
      hadj _ _ ((adjStep_directSum_left π₁ π₂ (g a) j).mpr hij) hiS
    obtain ⟨b, hb⟩ := (hsupp_left _ j.2).mp hjS
    refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩
    ext
    simpa [g] using congrArg Fin.val hb

lemma restrict_rightmost_right {k m n : ℕ}
    {σ : Equiv.Perm (Fin k)} {π₁ : Equiv.Perm (Fin m)} {π₂ : Equiv.Perm (Fin n)}
    {S : Finset (Fin (m + n))} (hadj : ∀ x y, AdjStep (directSum π₁ π₂) x y → x ∈ S → y ∈ S)
    {f : Fin k → Fin (m + n)}
    (hmono : ∀ a b, a < b → f a < f b)
    (hord : ∀ a b, σ a < σ b ↔ directSum π₁ π₂ (f a) < directSum π₁ π₂ (f b))
    (hsupp_right : ∀ x : Fin (m + n), m ≤ x.1 → (x ∈ S ↔ ∃ a : Fin k, f a = x))
    (hfr : ∀ a : Fin k, m ≤ (f a).1) :
    IsRightmostSupport σ π₂
      (Finset.univ.image (fun a : Fin k => (⟨(f a).1 - m, by have := hfr a; have := (f a).2; omega⟩ : Fin n))) := by
  let g : Fin k → Fin n := fun a => ⟨(f a).1 - m, by have := hfr a; have := (f a).2; omega⟩
  have hfg : ∀ a, f a = Fin.natAdd m (g a) := fun a => by
    ext
    simp only [Fin.val_natAdd, g]
    have := hfr a
    omega
  refine ⟨⟨g, ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    have h := hmono a b hab
    change (f a).1 < (f b).1 at h
    have ha := hfr a
    have hb := hfr b
    change (f a).1 - m < (f b).1 - m
    omega
  · intro a b
    have h := hord a b
    rw [hfg a, hfg b, directSum_natAdd, directSum_natAdd] at h
    simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h
  · intro x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  · intro i j hij hi
    rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
    have hiS : Fin.natAdd m (g a) ∈ S := (hsupp_right _ (by simp)).mpr ⟨a, hfg a⟩
    have hjS : Fin.natAdd m j ∈ S :=
      hadj _ _ ((adjStep_directSum_right π₁ π₂ (g a) j).mpr hij) hiS
    obtain ⟨b, hb⟩ := (hsupp_right _ (by simp)).mp hjS
    refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩
    ext
    change (f b).1 - m = j.1
    have hv := congrArg Fin.val hb
    simp only [Fin.val_natAdd] at hv
    have := hfr b
    omega

/-! ### 9. Exact `Fits` characterizations for direct-sum hosts -/

/-- Case A (`plain` decomposition): `Fits` of `λ ⊕ β` in `λ ⊕ π` for indecomposable `λ` (`|λ| ≥ 2`). -/
lemma fits_one_block {l b t : ℕ}
    {lam : Equiv.Perm (Fin l)} (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l)
    (β : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t)) (s : Fin (l + t) → Bool) :
    Abstract.Fits (permFam (directSum lam β) (directSum lam π)) s ↔
      Abstract.Fits
        (Abstract.plain (Fin l) (permFam β π) (permFam (directSum lam β) π))
        (s ∘ finSumFinEquiv) := by
  have hnc := no_adjStep_cross_of_left_indec hlam hl π
  have hcomp : s ∘ finSumFinEquiv = Sum.elim (s ∘ Fin.castAdd t) (s ∘ Fin.natAdd l) := by
    funext x; cases x <;> simp
  simp only [hcomp, Abstract.plain, Abstract.fits_either, Abstract.fits_cut,
    Abstract.fits_all, Abstract.fits_skip, true_and]
  constructor
  · intro hfit
    rw [fits_permFam_iff] at hfit
    rcases hfit with ⟨S, ⟨⟨f, hmono, hord, hsupp⟩, hadj⟩, hcov⟩
    let f₁ : Fin l → Fin (l + t) := fun a => f (Fin.castAdd b a)
    have hf₁_mono : ∀ a₁ a₂, a₁ < a₂ → f₁ a₁ < f₁ a₂ :=
      fun a₁ a₂ h => hmono _ _ h
    have hf₁_ord : ∀ a₁ a₂, lam a₁ < lam a₂ ↔
        directSum lam π (f₁ a₁) < directSum lam π (f₁ a₂) := by
      intro a₁ a₂
      have h := hord (Fin.castAdd b a₁) (Fin.castAdd b a₂)
      rw [directSum_castAdd, directSum_castAdd] at h
      exact h
    rcases occ_indec_in_directSum hlam hf₁_mono hf₁_ord with hL | hT
    · left
      let g₁ : Fin l → Fin l := fun a => ⟨(f₁ a).1, hL a⟩
      have hg₁_inj : Function.Injective g₁ := by
        intro a₁ a₂ heq
        rcases lt_trichotomy a₁ a₂ with h | rfl | h
        · exact absurd (congrArg Fin.val heq) (ne_of_lt (hf₁_mono a₁ a₂ h))
        · rfl
        · exact absurd (congrArg Fin.val heq).symm (ne_of_lt (hf₁_mono a₂ a₁ h))
      have hg₁_surj : Function.Surjective g₁ :=
        ((Fintype.bijective_iff_injective_and_card g₁).mpr ⟨hg₁_inj, rfl⟩).2
      have hfull : Abstract.full (s ∘ Fin.castAdd t) := by
        intro x
        obtain ⟨a, ha⟩ := hg₁_surj x
        have hfx : f (Fin.castAdd b a) = Fin.castAdd t x := by
          ext; simpa [g₁, f₁] using congrArg Fin.val ha
        exact hcov _ ((hsupp _).mpr ⟨Fin.castAdd b a, hfx⟩)
      have hf₂_ge : ∀ c : Fin b, l ≤ (f (Fin.natAdd l c)).1 := by
        intro c
        obtain ⟨a, ha⟩ := hg₁_surj ⟨l - 1, by omega⟩
        have hlt : f (Fin.castAdd b a) < f (Fin.natAdd l c) :=
          hmono _ _ (by change a.1 < l + c.1; omega)
        have hv : (f (Fin.castAdd b a)).1 = l - 1 := by simpa [g₁, f₁] using congrArg Fin.val ha
        change (f (Fin.castAdd b a)).1 < (f (Fin.natAdd l c)).1 at hlt
        omega
      refine ⟨hfull, ?_⟩
      rw [fits_permFam_iff]
      have hsupp_R : ∀ x : Fin (l + t), l ≤ x.1 →
          (x ∈ S ↔ ∃ c : Fin b, f (Fin.natAdd l c) = x) := by
        intro x hx
        rw [hsupp x]
        constructor
        · rintro ⟨u, rfl⟩
          have hu : ¬ u.1 < l := by
            intro hlt
            have : u = Fin.castAdd b ⟨u.1, hlt⟩ := by ext; simp
            rw [this] at hx
            have hlu := hL ⟨u.1, hlt⟩
            simp only [f₁] at hlu
            omega
          refine ⟨⟨u.1 - l, by omega⟩, ?_⟩
          congr 1; ext; simp; omega
        · rintro ⟨c, rfl⟩
          exact ⟨Fin.natAdd l c, rfl⟩
      have hR := restrict_rightmost_right hadj
        (f := fun c : Fin b => f (Fin.natAdd l c))
        (fun c₁ c₂ hc => hmono _ _ (by simp only [Fin.lt_def, Fin.val_natAdd]; omega))
        (fun c₁ c₂ => by
          have h := hord (Fin.natAdd l c₁) (Fin.natAdd l c₂)
          rw [directSum_natAdd, directSum_natAdd] at h
          simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h)
        hsupp_R hf₂_ge
      refine ⟨_, hR, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
      have hfx : Fin.natAdd l ⟨(f (Fin.natAdd l c)).1 - l, by have := hf₂_ge c; have := (f (Fin.natAdd l c)).2; omega⟩ =
          f (Fin.natAdd l c) := by
        ext; simp; have := hf₂_ge c; omega
      change s (Fin.natAdd l _) = false
      rw [hfx]
      exact hcov _ ((hsupp _).mpr ⟨Fin.natAdd l c, rfl⟩)
    · right
      have hf_ge : ∀ u : Fin (l + b), l ≤ (f u).1 := by
        intro u
        by_cases hu : u.1 = 0
        · have hu0 : u = Fin.castAdd b ⟨0, by omega⟩ := by ext; simp [hu]
          rw [hu0]
          exact hT ⟨0, by omega⟩
        · have hlt : Fin.castAdd b ⟨0, by omega⟩ < u := by
            change 0 < u.1; omega
          have := hmono _ _ hlt
          have h0 := hT ⟨0, by omega⟩
          simp only [f₁] at h0
          change (f (Fin.castAdd b ⟨0, by omega⟩)).1 < (f u).1 at this
          omega
      rw [fits_permFam_iff]
      have hR := restrict_rightmost_right hadj hmono hord
        (fun x _ => hsupp x) hf_ge
      refine ⟨_, hR, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      have hfx : Fin.natAdd l ⟨(f u).1 - l, by have := hf_ge u; have := (f u).2; omega⟩ = f u := by
        ext; simp; have := hf_ge u; omega
      change s (Fin.natAdd l _) = false
      rw [hfx]
      exact hcov _ ((hsupp _).mpr ⟨u, rfl⟩)
  · rintro (⟨hfull, hβ⟩ | hq)
    · rw [fits_permFam_iff] at hβ ⊢
      rcases hβ with ⟨S₂, hS₂, hcov₂⟩
      refine ⟨Finset.univ.map ⟨Fin.castAdd t, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
        S₂.map ⟨Fin.natAdd l, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
        rightmost_concat hnc (rightmost_self lam) hS₂, ?_⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases Finset.mem_map.mp hxL with ⟨i, _, rfl⟩
        exact hfull i
      · rcases Finset.mem_map.mp hxR with ⟨j, hj, rfl⟩
        exact hcov₂ j hj
    · rw [fits_permFam_iff] at hq ⊢
      rcases hq with ⟨S₂, hS₂, hcov₂⟩
      refine ⟨S₂.map ⟨Fin.natAdd l, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
        rightmost_embed_right hnc hS₂, ?_⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      exact hcov₂ j hj

/-- Case C (`inner` decomposition): `Fits` of `α ⊕ (λ ⊕ β)` in `λ ⊕ π` for indecomposable `α, λ`
with `|λ| ≥ 2`. -/
lemma fits_inner_block {a l b t : ℕ}
    {α : Equiv.Perm (Fin a)} (hα : IsSumIndecomposable α)
    {lam : Equiv.Perm (Fin l)} (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l)
    (β : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t)) (s : Fin (l + t) → Bool) :
    Abstract.Fits (permFam (directSum α (directSum lam β)) (directSum lam π)) s ↔
      Abstract.Fits
        (Abstract.either
          (Abstract.join (permFam α lam) (permFam (directSum lam β) π))
          (Abstract.join (Abstract.skip (Fin l))
            (permFam (directSum α (directSum lam β)) π)))
        (s ∘ finSumFinEquiv) := by
  have hnc := no_adjStep_cross_of_left_indec hlam hl π
  have hcomp : s ∘ finSumFinEquiv = Sum.elim (s ∘ Fin.castAdd t) (s ∘ Fin.natAdd l) := by
    funext x; cases x <;> simp
  simp only [hcomp, Abstract.fits_either, Abstract.fits_cut, Abstract.fits_skip, true_and]
  constructor
  · intro hfit
    rw [fits_permFam_iff] at hfit
    rcases hfit with ⟨S, ⟨⟨f, hmono, hord, hsupp⟩, hadj⟩, hcov⟩
    let fα : Fin a → Fin (l + t) := fun u => f (Fin.castAdd (l + b) u)
    have hfα_mono : ∀ u₁ u₂, u₁ < u₂ → fα u₁ < fα u₂ :=
      fun u₁ u₂ h => hmono _ _ h
    have hfα_ord : ∀ u₁ u₂, α u₁ < α u₂ ↔
        directSum lam π (fα u₁) < directSum lam π (fα u₂) := by
      intro u₁ u₂
      have h := hord (Fin.castAdd (l + b) u₁) (Fin.castAdd (l + b) u₂)
      rw [directSum_castAdd, directSum_castAdd] at h
      exact h
    rcases occ_indec_in_directSum hα hfα_mono hfα_ord with hL | hT
    · left
      let fq : Fin (l + b) → Fin (l + t) := fun v => f (Fin.natAdd a v)
      let fL : Fin l → Fin (l + t) := fun u => fq (Fin.castAdd b u)
      have hfL_mono : ∀ u₁ u₂, u₁ < u₂ → fL u₁ < fL u₂ := by
        intro u₁ u₂ h
        exact hmono _ _ (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
      have hfL_ord : ∀ u₁ u₂, lam u₁ < lam u₂ ↔
          directSum lam π (fL u₁) < directSum lam π (fL u₂) := by
        intro u₁ u₂
        have h := hord (Fin.natAdd a (Fin.castAdd b u₁)) (Fin.natAdd a (Fin.castAdd b u₂))
        rw [directSum_natAdd, directSum_natAdd, directSum_castAdd, directSum_castAdd] at h
        simpa only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd, add_lt_add_iff_left] using h
      have hfL_T : ∀ u : Fin l, l ≤ (fL u).1 := by
        rcases occ_indec_in_directSum hlam hfL_mono hfL_ord with hLL | hLT
        · exfalso
          let g : Fin (l + 1) → Fin l := fun i =>
            if hi : i.1 = 0 then ⟨(fα ⟨0, hα.1⟩).1, hL ⟨0, hα.1⟩⟩
            else ⟨(fL ⟨i.1 - 1, by omega⟩).1, hLL ⟨i.1 - 1, by omega⟩⟩
          have hg_inj : Function.Injective g := by
            intro i j heq
            by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
            · ext; omega
            · exfalso
              have hv : (fα ⟨0, hα.1⟩).1 = (fL ⟨j.1 - 1, by omega⟩).1 := by
                have h0 := congrArg Fin.val heq
                dsimp only [g] at h0
                rw [dite_eq_left hi, dite_eq_right hj] at h0
                exact h0
              have ha0 : 0 < a := hα.1
              have hlt : fα ⟨0, hα.1⟩ < fL ⟨j.1 - 1, by omega⟩ :=
                hmono _ _ (by change 0 < a + (j.1 - 1); omega)
              have hlt' : (fα ⟨0, hα.1⟩).1 < (fL ⟨j.1 - 1, by omega⟩).1 := hlt
              omega
            · exfalso
              have hv : (fL ⟨i.1 - 1, by omega⟩).1 = (fα ⟨0, hα.1⟩).1 := by
                have h0 := congrArg Fin.val heq
                dsimp only [g] at h0
                rw [dite_eq_right hi, dite_eq_left hj] at h0
                exact h0
              have ha0 : 0 < a := hα.1
              have hlt : fα ⟨0, hα.1⟩ < fL ⟨i.1 - 1, by omega⟩ :=
                hmono _ _ (by change 0 < a + (i.1 - 1); omega)
              have hlt' : (fα ⟨0, hα.1⟩).1 < (fL ⟨i.1 - 1, by omega⟩).1 := hlt
              omega
            · have hv : (fL ⟨i.1 - 1, by omega⟩).1 = (fL ⟨j.1 - 1, by omega⟩).1 := by
                have h0 := congrArg Fin.val heq
                dsimp only [g] at h0
                rw [dite_eq_right hi, dite_eq_right hj] at h0
                exact h0
              have hfin : (⟨i.1 - 1, by omega⟩ : Fin l) = ⟨j.1 - 1, by omega⟩ := by
                rcases lt_trichotomy (⟨i.1 - 1, by omega⟩ : Fin l) ⟨j.1 - 1, by omega⟩
                  with hlt | hEq | hgt
                · exact absurd hv (ne_of_lt (hfL_mono _ _ hlt))
                · exact hEq
                · exact absurd hv.symm (ne_of_lt (hfL_mono _ _ hgt))
              have hval : i.1 - 1 = j.1 - 1 := congrArg Fin.val hfin
              ext; omega
          have hcard := Fintype.card_le_of_injective g hg_inj
          simp only [Fintype.card_fin] at hcard
          omega
        · exact hLT
      have hfq_T : ∀ v : Fin (l + b), l ≤ (fq v).1 := by
        intro v
        by_cases hv : v.1 = 0
        · have hv0 : v = Fin.castAdd b ⟨0, hlam.1⟩ := by ext; simp [hv]
          rw [hv0]
          exact hfL_T ⟨0, hlam.1⟩
        · have hlt : Fin.natAdd a (Fin.castAdd b ⟨0, hlam.1⟩) < Fin.natAdd a v := by
            simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
          have := hmono _ _ hlt
          have h0 := hfL_T ⟨0, hlam.1⟩
          change (fL ⟨0, hlam.1⟩).1 < (fq v).1 at this
          omega
      have hsupp_L : ∀ x : Fin (l + t), x.1 < l → (x ∈ S ↔ ∃ u : Fin a, fα u = x) := by
        intro x hx
        rw [hsupp x]
        constructor
        · rintro ⟨w, rfl⟩
          have hw : w.1 < a := by
            by_contra hge
            have hw' : w = Fin.natAdd a ⟨w.1 - a, by omega⟩ := by ext; simp; omega
            rw [hw'] at hx
            have hqt := hfq_T ⟨w.1 - a, by omega⟩
            simp only [fq] at hqt
            omega
          refine ⟨⟨w.1, hw⟩, ?_⟩
          exact congrArg f (Fin.ext rfl)
        · rintro ⟨u, rfl⟩
          exact ⟨Fin.castAdd (l + b) u, rfl⟩
      have hsupp_R : ∀ x : Fin (l + t), l ≤ x.1 → (x ∈ S ↔ ∃ v : Fin (l + b), fq v = x) := by
        intro x hx
        rw [hsupp x]
        constructor
        · rintro ⟨w, rfl⟩
          have hw : ¬ w.1 < a := by
            intro hlt
            have hw' : w = Fin.castAdd (l + b) ⟨w.1, hlt⟩ := by ext; simp
            rw [hw'] at hx
            have hlw : (f (Fin.castAdd (l + b) ⟨w.1, hlt⟩)).1 < l := hL ⟨w.1, hlt⟩
            omega
          refine ⟨⟨w.1 - a, by omega⟩, ?_⟩
          exact congrArg f (Fin.ext (by simp only [Fin.val_natAdd]; omega))
        · rintro ⟨v, rfl⟩
          exact ⟨Fin.natAdd a v, rfl⟩
      have hSL := restrict_rightmost_left hadj hfα_mono hfα_ord hsupp_L hL
      have hSR := restrict_rightmost_right hadj
        (f := fq)
        (fun v₁ v₂ hv => hmono _ _ (by simp only [Fin.lt_def, Fin.val_natAdd]; omega))
        (fun v₁ v₂ => by
          have h := hord (Fin.natAdd a v₁) (Fin.natAdd a v₂)
          rw [directSum_natAdd, directSum_natAdd] at h
          simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h)
        hsupp_R hfq_T
      constructor
      · rw [fits_permFam_iff]
        refine ⟨_, hSL, ?_⟩
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        have hfx : Fin.castAdd t ⟨(fα u).1, hL u⟩ = fα u := by ext; simp
        change s (Fin.castAdd t _) = false
        rw [hfx]
        exact hcov _ ((hsupp _).mpr ⟨Fin.castAdd (l + b) u, rfl⟩)
      · rw [fits_permFam_iff]
        refine ⟨_, hSR, ?_⟩
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
        have hfx : Fin.natAdd l ⟨(fq v).1 - l, by have := hfq_T v; have := (fq v).2; omega⟩ = fq v := by
          ext; simp; have := hfq_T v; omega
        change s (Fin.natAdd l _) = false
        rw [hfx]
        exact hcov _ ((hsupp _).mpr ⟨Fin.natAdd a v, rfl⟩)
    · right
      have hf_ge : ∀ w : Fin (a + (l + b)), l ≤ (f w).1 := by
        intro w
        by_cases hw : w.1 = 0
        · have hw0 : w = Fin.castAdd (l + b) ⟨0, hα.1⟩ := by ext; simp [hw]
          rw [hw0]
          exact hT ⟨0, hα.1⟩
        · have hlt : Fin.castAdd (l + b) ⟨0, hα.1⟩ < w := by change 0 < w.1; omega
          have := hmono _ _ hlt
          have h0 := hT ⟨0, hα.1⟩
          change (fα ⟨0, hα.1⟩).1 < (f w).1 at this
          omega
      rw [fits_permFam_iff]
      have hR := restrict_rightmost_right hadj hmono hord (fun x _ => hsupp x) hf_ge
      refine ⟨_, hR, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      have hfx : Fin.natAdd l ⟨(f w).1 - l, by have := hf_ge w; have := (f w).2; omega⟩ = f w := by
        ext; simp; have := hf_ge w; omega
      change s (Fin.natAdd l _) = false
      rw [hfx]
      exact hcov _ ((hsupp _).mpr ⟨w, rfl⟩)
  · rintro (⟨hαL, hqT⟩ | hpT)
    · rw [fits_permFam_iff] at hαL hqT ⊢
      rcases hαL with ⟨S₁, hS₁, hcov₁⟩
      rcases hqT with ⟨S₂, hS₂, hcov₂⟩
      refine ⟨S₁.map ⟨Fin.castAdd t, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
        S₂.map ⟨Fin.natAdd l, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
        rightmost_concat hnc hS₁ hS₂, ?_⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases Finset.mem_map.mp hxL with ⟨i, hi, rfl⟩
        exact hcov₁ i hi
      · rcases Finset.mem_map.mp hxR with ⟨j, hj, rfl⟩
        exact hcov₂ j hj
    · rw [fits_permFam_iff] at hpT ⊢
      rcases hpT with ⟨S₂, hS₂, hcov₂⟩
      refine ⟨S₂.map ⟨Fin.natAdd l, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
        rightmost_embed_right hnc hS₂, ?_⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      exact hcov₂ j hj

/-- Case B (`padded` decomposition): `Fits` of `α ⊕ (λ ⊕ β)` in `α ⊕ (λ ⊕ π)` for indecomposable
`α, λ` with `|λ| ≥ 2`. -/
lemma fits_two_block {a l b t : ℕ}
    {α : Equiv.Perm (Fin a)} (hα : IsSumIndecomposable α)
    {lam : Equiv.Perm (Fin l)} (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l)
    (β : Equiv.Perm (Fin b)) (π : Equiv.Perm (Fin t)) (s : Fin (a + (l + t)) → Bool) :
    Abstract.Fits (permFam (directSum α (directSum lam β)) (directSum α (directSum lam π))) s ↔
      Abstract.Fits
        (Abstract.padded (Fin a) (permFam α lam) (permFam β π)
          (permFam (directSum lam β) π) (permFam (directSum α (directSum lam β)) π))
        (s ∘ (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv).trans finSumFinEquiv) := by
  have hnc_top : ∀ x y : Fin (a + (l + t)),
      AdjStep (directSum α (directSum lam π)) x y → (x.1 < a ↔ y.1 < a) := by
    intro x y hxy
    rcases hxy with ⟨hpos, hval⟩
    constructor
    · intro hx
      by_contra hy
      have halt : a - 1 < a := by have := hα.1; omega
      have hlt0 : 0 < l := by omega
      have hdx : directSum α (directSum lam π) x = Fin.castAdd (l + t) (α ⟨a - 1, halt⟩) := by
        have hxa : x = Fin.castAdd (l + t) ⟨a - 1, halt⟩ := by ext; simp; omega
        rw [hxa, directSum_castAdd]
      have hdy : directSum α (directSum lam π) y =
          Fin.natAdd a (Fin.castAdd t (lam ⟨0, hlt0⟩)) := by
        have hya : y = Fin.natAdd a (Fin.castAdd t ⟨0, hlt0⟩) := by ext; simp; omega
        rw [hya, directSum_natAdd, directSum_castAdd]
      rw [hdx, hdy] at hval
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      have hlt := (α ⟨a - 1, halt⟩).2
      have hzero := isSumIndecomposable_zero_ne_zero hlam hl
      omega
    · intro hy
      omega
  have hcomp : s ∘ (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv).trans finSumFinEquiv =
      Sum.elim (s ∘ Fin.castAdd (l + t)) ((s ∘ Fin.natAdd a) ∘ finSumFinEquiv) := by
    funext x
    rcases x with u | (v | w) <;> simp
  rw [hcomp, Abstract.padded, Abstract.fits_either, Abstract.fits_cut, Abstract.fits_cut,
    Abstract.fits_all]
  simp only [Abstract.fits_skip, true_and]
  rw [← fits_one_block hlam hl β π (s ∘ Fin.natAdd a)]
  rw [← fits_inner_block hα hlam hl β π (s ∘ Fin.natAdd a)]
  constructor
  · intro hfit
    rw [fits_permFam_iff] at hfit
    rcases hfit with ⟨S, ⟨⟨f, hmono, hord, hsupp⟩, hadj⟩, hcov⟩
    let fα : Fin a → Fin (a + (l + t)) := fun u => f (Fin.castAdd (l + b) u)
    have hfα_mono : ∀ u₁ u₂, u₁ < u₂ → fα u₁ < fα u₂ :=
      fun u₁ u₂ h => hmono _ _ h
    have hfα_ord : ∀ u₁ u₂, α u₁ < α u₂ ↔
        directSum α (directSum lam π) (fα u₁) < directSum α (directSum lam π) (fα u₂) := by
      intro u₁ u₂
      have h := hord (Fin.castAdd (l + b) u₁) (Fin.castAdd (l + b) u₂)
      rw [directSum_castAdd, directSum_castAdd] at h
      exact h
    rcases occ_indec_in_directSum hα hfα_mono hfα_ord with hA | hLT
    · left
      let gA : Fin a → Fin a := fun u => ⟨(fα u).1, hA u⟩
      have hgA_inj : Function.Injective gA := by
        intro u₁ u₂ heq
        rcases lt_trichotomy u₁ u₂ with h | rfl | h
        · exact absurd (congrArg Fin.val heq) (ne_of_lt (hfα_mono u₁ u₂ h))
        · rfl
        · exact absurd (congrArg Fin.val heq).symm (ne_of_lt (hfα_mono u₂ u₁ h))
      have hgA_surj : Function.Surjective gA :=
        ((Fintype.bijective_iff_injective_and_card gA).mpr ⟨hgA_inj, rfl⟩).2
      have hfull : Abstract.full (s ∘ Fin.castAdd (l + t)) := by
        intro x
        obtain ⟨u, hu⟩ := hgA_surj x
        have hfx : f (Fin.castAdd (l + b) u) = Fin.castAdd (l + t) x := by
          ext; simpa [gA, fα] using congrArg Fin.val hu
        exact hcov _ ((hsupp _).mpr ⟨Fin.castAdd (l + b) u, hfx⟩)
      have hfq_ge : ∀ v : Fin (l + b), a ≤ (f (Fin.natAdd a v)).1 := by
        intro v
        obtain ⟨u, hu⟩ := hgA_surj ⟨a - 1, by have := hα.1; omega⟩
        have hlt : f (Fin.castAdd (l + b) u) < f (Fin.natAdd a v) :=
          hmono _ _ (by change u.1 < a + v.1; omega)
        have hv : (f (Fin.castAdd (l + b) u)).1 = a - 1 := by
          simpa [gA, fα] using congrArg Fin.val hu
        change (f (Fin.castAdd (l + b) u)).1 < (f (Fin.natAdd a v)).1 at hlt
        omega
      have hsupp_R : ∀ x : Fin (a + (l + t)), a ≤ x.1 →
          (x ∈ S ↔ ∃ v : Fin (l + b), f (Fin.natAdd a v) = x) := by
        intro x hx
        rw [hsupp x]
        constructor
        · rintro ⟨w, rfl⟩
          have hw : ¬ w.1 < a := by
            intro hlt
            have hw' : w = Fin.castAdd (l + b) ⟨w.1, hlt⟩ := by ext; simp
            rw [hw'] at hx
            have haw := hA ⟨w.1, hlt⟩
            simp only [fα] at haw
            omega
          refine ⟨⟨w.1 - a, by omega⟩, ?_⟩
          exact congrArg f (Fin.ext (by simp only [Fin.val_natAdd]; omega))
        · rintro ⟨v, rfl⟩
          exact ⟨Fin.natAdd a v, rfl⟩
      have hR := restrict_rightmost_right hadj
        (f := fun v : Fin (l + b) => f (Fin.natAdd a v))
        (fun v₁ v₂ hv => hmono _ _ (by simp only [Fin.lt_def, Fin.val_natAdd]; omega))
        (fun v₁ v₂ => by
          have h := hord (Fin.natAdd a v₁) (Fin.natAdd a v₂)
          rw [directSum_natAdd, directSum_natAdd] at h
          simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h)
        hsupp_R hfq_ge
      refine ⟨hfull, ?_⟩
      rw [fits_permFam_iff]
      refine ⟨_, hR, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      have hfx : Fin.natAdd a ⟨(f (Fin.natAdd a v)).1 - a, by have := hfq_ge v; have := (f (Fin.natAdd a v)).2; omega⟩ =
          f (Fin.natAdd a v) := by
        ext; simp; have := hfq_ge v; omega
      change s (Fin.natAdd a _) = false
      rw [hfx]
      exact hcov _ ((hsupp _).mpr ⟨Fin.natAdd a v, rfl⟩)
    · right
      have hf_ge : ∀ w : Fin (a + (l + b)), a ≤ (f w).1 := by
        intro w
        by_cases hw : w.1 = 0
        · have hw0 : w = Fin.castAdd (l + b) ⟨0, hα.1⟩ := by ext; simp [hw]
          rw [hw0]
          exact hLT ⟨0, hα.1⟩
        · have hlt : Fin.castAdd (l + b) ⟨0, hα.1⟩ < w := by change 0 < w.1; omega
          have := hmono _ _ hlt
          have h0 := hLT ⟨0, hα.1⟩
          change (fα ⟨0, hα.1⟩).1 < (f w).1 at this
          omega
      rw [fits_permFam_iff]
      have hR := restrict_rightmost_right hadj hmono hord (fun x _ => hsupp x) hf_ge
      refine ⟨_, hR, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      have hfx : Fin.natAdd a ⟨(f w).1 - a, by have := hf_ge w; have := (f w).2; omega⟩ = f w := by
        ext; simp; have := hf_ge w; omega
      change s (Fin.natAdd a _) = false
      rw [hfx]
      exact hcov _ ((hsupp _).mpr ⟨w, rfl⟩)
  · rintro (⟨hfull, hqLT⟩ | hpLT)
    · rw [fits_permFam_iff] at hqLT ⊢
      rcases hqLT with ⟨S₂, hS₂, hcov₂⟩
      refine ⟨Finset.univ.map ⟨Fin.castAdd (l + t), fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
        S₂.map ⟨Fin.natAdd a, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
        rightmost_concat hnc_top (rightmost_self α) hS₂, ?_⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases Finset.mem_map.mp hxL with ⟨i, _, rfl⟩
        exact hfull i
      · rcases Finset.mem_map.mp hxR with ⟨j, hj, rfl⟩
        exact hcov₂ j hj
    · rw [fits_permFam_iff] at hpLT ⊢
      rcases hpLT with ⟨S₂, hS₂, hcov₂⟩
      refine ⟨S₂.map ⟨Fin.natAdd a, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
        rightmost_embed_right hnc_top hS₂, ?_⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      exact hcov₂ j hj

/-- Case D (`|λ| = 1`, `|α| ≥ 2`): prefix-block rigidity for `α ⊕ 1^m` in `α ⊕ 1^n`. -/
lemma fits_singleton_prefix {a m n : ℕ}
    {α : Equiv.Perm (Fin a)} (hα : IsSumIndecomposable α) (ha : 2 ≤ a)
    (s : Fin (a + 1 * n) → Bool) :
    Abstract.Fits
        (permFam (directSum α (permPow (Equiv.refl (Fin 1)) m))
          (directSum α (permPow (Equiv.refl (Fin 1)) n))) s ↔
      Abstract.Fits
        (Abstract.join (Abstract.allPos (Fin a))
          (permFam (permPow (Equiv.refl (Fin 1)) m) (permPow (Equiv.refl (Fin 1)) n)))
        (s ∘ finSumFinEquiv) := by
  let lam1 := Equiv.refl (Fin 1)
  have hnc := no_adjStep_cross_of_left_indec hα ha (permPow lam1 n)
  have hcomp : s ∘ finSumFinEquiv = Sum.elim (s ∘ Fin.castAdd (1 * n)) (s ∘ Fin.natAdd a) := by
    funext x; cases x <;> simp
  rw [hcomp, Abstract.fits_cut, Abstract.fits_all]
  constructor
  · intro hfit
    rw [fits_permFam_iff] at hfit
    rcases hfit with ⟨S, ⟨⟨f, hmono, hord, hsupp⟩, hadj⟩, hcov⟩
    let fα : Fin a → Fin (a + 1 * n) := fun u => f (Fin.castAdd (1 * m) u)
    have hfα_mono : ∀ u₁ u₂, u₁ < u₂ → fα u₁ < fα u₂ :=
      fun u₁ u₂ h => hmono _ _ h
    have hfα_ord : ∀ u₁ u₂, α u₁ < α u₂ ↔
        directSum α (permPow lam1 n) (fα u₁) < directSum α (permPow lam1 n) (fα u₂) := by
      intro u₁ u₂
      have h := hord (Fin.castAdd (1 * m) u₁) (Fin.castAdd (1 * m) u₂)
      rw [directSum_castAdd, directSum_castAdd] at h
      exact h
    have hA : ∀ u : Fin a, (fα u).1 < a := by
      rcases occ_indec_in_directSum hα hfα_mono hfα_ord with hL | hR
      · exact hL
      · exfalso
        obtain ⟨u₁, u₂, hlt, hinv⟩ := isSumIndecomposable_has_inversion hα ha
        have hfl : fα u₁ < fα u₂ := hfα_mono u₁ u₂ hlt
        have hdv : directSum α (permPow lam1 n) (fα u₂) <
            directSum α (permPow lam1 n) (fα u₁) := (hfα_ord u₂ u₁).mp hinv
        have hr1 := hR u₁
        have hr2 := hR u₂
        have hb1 : (fα u₁).1 - a < 1 * n := by have := (fα u₁).2; omega
        have hb2 : (fα u₂).1 - a < 1 * n := by have := (fα u₂).2; omega
        have e1 : fα u₁ = Fin.natAdd a ⟨(fα u₁).1 - a, hb1⟩ := by ext; simp; omega
        have e2 : fα u₂ = Fin.natAdd a ⟨(fα u₂).1 - a, hb2⟩ := by ext; simp; omega
        rw [e1, e2, directSum_natAdd, directSum_natAdd] at hdv
        have hp1 : (permPow lam1 n ⟨(fα u₁).1 - a, hb1⟩).1 = (fα u₁).1 - a :=
          permPow_one_apply (n := n) ⟨(fα u₁).1 - a, hb1⟩
        have hp2 : (permPow lam1 n ⟨(fα u₂).1 - a, hb2⟩).1 = (fα u₂).1 - a :=
          permPow_one_apply (n := n) ⟨(fα u₂).1 - a, hb2⟩
        have hdv' : a + (permPow lam1 n ⟨(fα u₂).1 - a, hb2⟩).1 <
            a + (permPow lam1 n ⟨(fα u₁).1 - a, hb1⟩).1 := hdv
        have hfl' : (fα u₁).1 < (fα u₂).1 := hfl
        omega
    let gA : Fin a → Fin a := fun u => ⟨(fα u).1, hA u⟩
    have hgA_inj : Function.Injective gA := by
      intro u₁ u₂ heq
      rcases lt_trichotomy u₁ u₂ with h | rfl | h
      · exact absurd (congrArg Fin.val heq) (ne_of_lt (hfα_mono u₁ u₂ h))
      · rfl
      · exact absurd (congrArg Fin.val heq).symm (ne_of_lt (hfα_mono u₂ u₁ h))
    have hgA_surj : Function.Surjective gA :=
      ((Fintype.bijective_iff_injective_and_card gA).mpr ⟨hgA_inj, rfl⟩).2
    have hfull : Abstract.full (s ∘ Fin.castAdd (1 * n)) := by
      intro x
      obtain ⟨u, hu⟩ := hgA_surj x
      have hfx : f (Fin.castAdd (1 * m) u) = Fin.castAdd (1 * n) x := by
        ext; simpa [gA, fα] using congrArg Fin.val hu
      exact hcov _ ((hsupp _).mpr ⟨Fin.castAdd (1 * m) u, hfx⟩)
    have hfm_ge : ∀ v : Fin (1 * m), a ≤ (f (Fin.natAdd a v)).1 := by
      intro v
      obtain ⟨u, hu⟩ := hgA_surj ⟨a - 1, by omega⟩
      have hlt : f (Fin.castAdd (1 * m) u) < f (Fin.natAdd a v) :=
        hmono _ _ (by change u.1 < a + v.1; omega)
      have hv : (f (Fin.castAdd (1 * m) u)).1 = a - 1 := by
        simpa [gA, fα] using congrArg Fin.val hu
      change (f (Fin.castAdd (1 * m) u)).1 < (f (Fin.natAdd a v)).1 at hlt
      omega
    have hsupp_R : ∀ x : Fin (a + 1 * n), a ≤ x.1 →
        (x ∈ S ↔ ∃ v : Fin (1 * m), f (Fin.natAdd a v) = x) := by
      intro x hx
      rw [hsupp x]
      constructor
      · rintro ⟨w, rfl⟩
        have hw : ¬ w.1 < a := by
          intro hlt
          have hw' : w = Fin.castAdd (1 * m) ⟨w.1, hlt⟩ := by ext; simp
          rw [hw'] at hx
          have haw := hA ⟨w.1, hlt⟩
          simp only [fα] at haw
          omega
        refine ⟨⟨w.1 - a, by omega⟩, ?_⟩
        congr 1; ext; simp; omega
      · rintro ⟨v, rfl⟩
        exact ⟨Fin.natAdd a v, rfl⟩
    have hR := restrict_rightmost_right hadj
      (f := fun v : Fin (1 * m) => f (Fin.natAdd a v))
      (fun v₁ v₂ hv => hmono _ _ (by simp only [Fin.lt_def, Fin.val_natAdd]; omega))
      (fun v₁ v₂ => by
        have h := hord (Fin.natAdd a v₁) (Fin.natAdd a v₂)
        rw [directSum_natAdd, directSum_natAdd] at h
        simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h)
      hsupp_R hfm_ge
    refine ⟨hfull, ?_⟩
    rw [fits_permFam_iff]
    refine ⟨_, hR, ?_⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    have hfx : Fin.natAdd a ⟨(f (Fin.natAdd a v)).1 - a, by have := hfm_ge v; have := (f (Fin.natAdd a v)).2; omega⟩ =
        f (Fin.natAdd a v) := by
      ext; simp; have := hfm_ge v; omega
    change s (Fin.natAdd a _) = false
    rw [hfx]
    exact hcov _ ((hsupp _).mpr ⟨Fin.natAdd a v, rfl⟩)
  · rintro ⟨hfull, hR⟩
    rw [fits_permFam_iff] at hR ⊢
    rcases hR with ⟨S₂, hS₂, hcov₂⟩
    refine ⟨Finset.univ.map ⟨Fin.castAdd (1 * n), fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
      S₂.map ⟨Fin.natAdd a, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
      rightmost_concat hnc (rightmost_self α) hS₂, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · rcases Finset.mem_map.mp hxL with ⟨i, _, rfl⟩
      exact hfull i
    · rcases Finset.mem_map.mp hxR with ⟨j, hj, rfl⟩
      exact hcov₂ j hj

/-! ### 10. Pointwise left-peeling identity for `permPow` along `Fin.cast` -/

lemma permPow_succ_left_eq {l : ℕ} (lam : Equiv.Perm (Fin l)) (k : ℕ)
    (i : Fin (l * (k + 1))) :
    (permPow lam (k + 1) i).1 =
      (directSum lam (permPow lam k) (Fin.cast (by ring) i)).1 := by
  induction k with
  | zero =>
    have hi_lt : i.1 < l := by have := i.2; omega
    have hcast : Fin.cast (by ring) i = Fin.castAdd (l * 0) ⟨i.1, hi_lt⟩ := by ext; simp
    have hlhs : permPow lam (0 + 1) i =
        directSum (permPow lam 0) lam (Fin.natAdd (l * 0) ⟨i.1, hi_lt⟩) :=
      congrArg (permPow lam (0 + 1)) (by ext; simp)
    rw [hcast, directSum_castAdd, hlhs, directSum_natAdd]
    simp
  | succ k ih =>
    have hmul : l * (k + 1) = l * k + l := Nat.mul_succ l k
    have hmul2 : l * (k + 1 + 1) = l * (k + 1) + l := Nat.mul_succ l (k + 1)
    have hcast_top : l * (k + 1 + 1) = l + l * (k + 1) := by ring
    have hcast_mid : l * (k + 1) = l + l * k := by ring
    have hl_le : l ≤ l * (k + 1) := Nat.le_mul_of_pos_right l (Nat.succ_pos k)
    by_cases h1 : i.1 < l
    · have hi_lt : i.1 < l * (k + 1) := lt_of_lt_of_le h1 hl_le
      have hct : Fin.cast hcast_top i = Fin.castAdd (l * (k + 1)) ⟨i.1, h1⟩ := by ext; simp
      have hlhs : permPow lam (k + 1 + 1) i =
          directSum (permPow lam (k + 1)) lam (Fin.castAdd l ⟨i.1, hi_lt⟩) :=
        congrArg (permPow lam (k + 1 + 1)) (by ext; simp)
      rw [hct, directSum_castAdd, hlhs, directSum_castAdd]
      have hih := ih ⟨i.1, hi_lt⟩
      have hcm : Fin.cast hcast_mid (⟨i.1, hi_lt⟩ : Fin (l * (k + 1))) =
          Fin.castAdd (l * k) ⟨i.1, h1⟩ := by ext; simp
      rw [hcm, directSum_castAdd] at hih
      simpa using hih
    · by_cases h2 : i.1 < l * (k + 1)
      · have hsub_lt : i.1 - l < l * k := by omega
        have hct : Fin.cast hcast_top i =
            Fin.natAdd l (Fin.castAdd l ⟨i.1 - l, hsub_lt⟩) := by
          ext; simp; omega
        have hlhs : permPow lam (k + 1 + 1) i =
            directSum (permPow lam (k + 1)) lam (Fin.castAdd l ⟨i.1, h2⟩) :=
          congrArg (permPow lam (k + 1 + 1)) (by ext; simp)
        rw [hct, directSum_natAdd, hlhs, directSum_castAdd]
        change (permPow lam (k + 1) ⟨i.1, h2⟩).1 =
          l + (directSum (permPow lam k) lam (Fin.castAdd l ⟨i.1 - l, hsub_lt⟩)).1
        rw [directSum_castAdd]
        have hih := ih ⟨i.1, h2⟩
        have hcm : Fin.cast hcast_mid (⟨i.1, h2⟩ : Fin (l * (k + 1))) =
            Fin.natAdd l ⟨i.1 - l, hsub_lt⟩ := by
          ext; simp; omega
        rw [hcm, directSum_natAdd] at hih
        simpa using hih
      · have hsub_lt : i.1 - l * (k + 1) < l := by have := i.2; omega
        have hct : Fin.cast hcast_top i =
            Fin.natAdd l (Fin.natAdd (l * k) ⟨i.1 - l * (k + 1), hsub_lt⟩) := by
          ext; simp; omega
        have hlhs : permPow lam (k + 1 + 1) i =
            directSum (permPow lam (k + 1)) lam
              (Fin.natAdd (l * (k + 1)) ⟨i.1 - l * (k + 1), hsub_lt⟩) :=
          congrArg (permPow lam (k + 1 + 1)) (by ext; simp; omega)
        rw [hct, directSum_natAdd, hlhs, directSum_natAdd]
        change l * (k + 1) + (lam ⟨i.1 - l * (k + 1), hsub_lt⟩).1 =
          l + (directSum (permPow lam k) lam
            (Fin.natAdd (l * k) ⟨i.1 - l * (k + 1), hsub_lt⟩)).1
        rw [directSum_natAdd]
        simp only [Fin.val_natAdd]
        omega

end SmithConjecture35
