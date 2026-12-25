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
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Abstract Signed-Cover Framework for `SmithConjecture35`

Generalizes the finite-family signed-cover dual and two-block cancellation identity to
arbitrary (possibly nonzero) `EZ e`, plus exact recurrences for iterated block families.
-/

@[expose] public section

open scoped Classical

namespace SmithConjecture35.Abstract

variable {V W U : Type}

/-- Indicator function `1` if `p`, `0` otherwise. -/
noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

/-- Alternating weight `-1` for `true`, `+1` for `false`. -/
def wt (b : Bool) : ℤ := if b then -1 else 1

/-- Alternating sum over boolean assignments on a finite type `V`. -/
noncomputable def alt {V : Type} [Fintype V] (f : (V → Bool) → ℤ) : ℤ :=
  ∑ s : V → Bool, (∏ v, wt (s v)) * f s

lemma alt_eq_sum [Fintype V] [DecidableEq V] (f : (V → Bool) → ℤ) :
    alt f = ∑ s : V → Bool, (∏ v, wt (s v)) * f s := by
  unfold alt
  exact Finset.sum_congr (by ext s; simp) (fun _ _ => rfl)

lemma prod_ind [Fintype V] (p : V → Prop) :
    (∏ i, ind (p i)) = ind (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · have e (i : V) : ind (p i) = 1 := by simp [ind, h i]
    rw [show ind (∀ i, p i) = 1 by simp [ind, h]]
    simp only [e, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [show ind (∀ i, p i) = 0 by simp [ind, h]]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [ind, hi]

lemma sieve [Fintype V] (p : V → Prop) :
    alt (fun s => ind (∀ v, s v = true → p v)) = ind (¬∃ v, p v) := by
  calc
    _ = ∏ v, ∑ b : Bool, wt b * ind (b = true → p v) := by
      rw [Fintype.prod_sum (κ := fun _ : V => Bool)]
      unfold alt
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, prod_ind]
    _ = ∏ v, ind (¬p v) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : p i <;> simp [wt, ind, h]
    _ = _ := by rw [prod_ind, not_exists]

lemma exchange [Fintype V] [Fintype W]
    (f : (V → Bool) → (W → Bool) → ℤ) :
    alt (fun s => alt (f s)) = alt (fun t => alt (fun s => f s t)) := by
  unfold alt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma alt_equiv [Fintype V] [Fintype W] (e : V ≃ W) (f : (W → Bool) → ℤ) :
    alt f = alt (fun s : V → Bool => f (s ∘ e.symm)) := by
  unfold alt
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)).symm _ _ ?_
  intro s
  have hprod : (∏ w : W, wt (s w)) = ∏ v : V, wt ((s ∘ e) v) :=
    (Fintype.prod_equiv e (fun v => wt ((s ∘ e) v)) (fun w => wt (s w))
      (fun _ => rfl)).symm
  have hfun : (s ∘ e) ∘ e.symm = s := by
    funext w
    simp
  change (∏ w, wt (s w)) * f s = (∏ v, wt (s (e v))) * f ((s ∘ e) ∘ e.symm)
  rw [hfun]
  exact congrArg (· * f s) hprod

lemma alt_split [Fintype V] [Fintype W] (f : (V ⊕ W → Bool) → ℤ) :
    alt f = alt (fun s : V → Bool =>
      alt (fun t : W → Bool => f (Sum.elim s t))) := by
  unfold alt
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  have hsum := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool).symm
    (fun st => (∏ v, wt (st.1 v)) *
      ((∏ w, wt (st.2 w)) * f (Sum.elim st.1 st.2)))
    (fun u => (∏ i, wt (u i)) * f u)
    (by
      rintro ⟨s, t⟩
      change (∏ v, wt (s v)) * ((∏ w, wt (t w)) * f (Sum.elim s t)) =
        (∏ i, wt (Sum.elim s t i)) * f (Sum.elim s t)
      rw [Fintype.prod_sum_type, mul_assoc]
      rfl)
  refine hsum.trans ?_
  exact Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)

lemma alt_sub [Fintype V] (f g : (V → Bool) → ℤ) :
    alt (fun s => f s - g s) = alt f - alt g := by
  simp [alt, mul_sub, Finset.sum_sub_distrib]

lemma alt_mul_left [Fintype V] (c : ℤ) (f : (V → Bool) → ℤ) :
    alt (fun s => c * f s) = c * alt f := by
  unfold alt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma alt_const [Fintype V] [Nonempty V] (z : ℤ) :
    alt (fun _ : V → Bool => z) = 0 := by
  have h := sieve (fun _ : V => True)
  have hz : (∑ s : V → Bool, ∏ v, wt (s v)) = 0 := by
    simpa [alt, ind] using h
  simp only [alt, ← Finset.sum_mul, hz, zero_mul]

/-- The all-`false` assignment, corresponding to selecting the full block. -/
def full (s : V → Bool) : Prop := ∀ v, s v = false

lemma alt_full [Fintype V] :
    alt (fun s : V → Bool => ind (full s)) = 1 := by
  have h := sieve (fun _ : V => False)
  have a (s : V → Bool) : (∀ v, s v = true → False) = full s := by
    simp [full]
  simp_rw [a] at h
  rw [h]
  simp [ind]

lemma marginal [Fintype V] [Nonempty V] (g h : Prop) (hh : h → g) :
    alt (fun s : V → Bool => ind (¬ ((full s ∧ g) ∨ h))) =
      ind (¬g) - ind (¬h) := by
  by_cases b : h
  · simp only [b, hh b, or_true, alt_const, sub_self]
  by_cases a : g
  · have compl : (fun s : V → Bool => ind (¬ ((full s ∧ g) ∨ h))) =
        fun s => 1 - ind (full s) := by
      funext s
      by_cases c : full s <;> simp [ind, c, a, b]
    rw [compl, alt_sub, alt_const, alt_full]
    simp [ind, a, b]
  · simp [a, b, alt_const]

/-- A finite indexed family of subsets of a finite position set `V`. -/
structure Fam (V : Type) where
  Idx : Type
  [fin : Fintype Idx]
  pos : Idx → V → Prop

attribute [instance] Fam.fin

/-- `Fits e s` holds when the selected set `{v | s v = false}` contains some member of `e`. -/
def Fits (e : Fam V) (s : V → Bool) : Prop :=
  ∃ i, ∀ v, e.pos i v → s v = false

/-- Signed sum of covering subfamilies of `e`. -/
noncomputable def EZ (e : Fam V) : ℤ :=
  alt (fun a : e.Idx → Bool => ind (∀ v, ∃ i, a i = true ∧ e.pos i v))

/-- Position-avoidance dual for finite subset families. -/
theorem dual [Fintype V] (e : Fam V) :
    EZ e = alt (fun s => ind (¬Fits e s)) := by
  let test := fun (a : e.Idx → Bool) (s : V → Bool) =>
    ind (∀ v, s v = true → ¬∃ i, a i = true ∧ e.pos i v)
  calc
    EZ e = alt (fun a => alt (test a)) := by
      unfold EZ
      apply congrArg alt
      funext a
      unfold test
      rw [sieve]
      simp
    _ = _ := by
      rw [exchange test]
      apply congrArg alt
      funext s
      have eq : (fun a => test a s) =
          fun a => ind (∀ i, a i = true → ∀ v, e.pos i v → s v = false) := by
        funext a
        apply congrArg ind
        apply propext
        constructor
        · intro h i hi v hv
          cases hs : s v with
          | false => rfl
          | true => exact (h v hs ⟨i, hi, hv⟩).elim
        · rintro h v hv ⟨i, hi, hp⟩
          exact Bool.noConfusion (hv.symm.trans (h i hi v hp))
      rw [eq, sieve]
      rfl

/-- `EZ` depends on `e` only through its `Fits` predicate up to bijection on `V`. -/
theorem EZ_eq_of_equiv_fits [Fintype V] [Fintype W] (φ : V ≃ W)
    (e₁ : Fam V) (e₂ : Fam W)
    (hfits : ∀ s : W → Bool, Fits e₂ s ↔ Fits e₁ (s ∘ φ)) :
    EZ e₂ = EZ e₁ := by
  rw [dual, dual, alt_equiv φ]
  apply congrArg alt
  funext s
  have h := hfits (s ∘ φ.symm)
  have hcomp : (s ∘ φ.symm) ∘ φ = s := by
    funext v
    simp
  rw [hcomp] at h
  rw [h]

def allPos (V : Type) : Fam V := { Idx := Unit, fin := inferInstance, pos := fun _ _ => True }
def skip (V : Type) : Fam V := { Idx := Unit, fin := inferInstance, pos := fun _ _ => False }
def nonePos (V : Type) : Fam V := { Idx := Empty, fin := inferInstance, pos := fun _ _ => False }

def either (e f : Fam V) : Fam V :=
  { Idx := e.Idx ⊕ f.Idx, fin := inferInstance, pos := Sum.elim e.pos f.pos }

def join (e : Fam V) (f : Fam W) : Fam (V ⊕ W) :=
  { Idx := e.Idx × f.Idx, fin := inferInstance,
    pos := fun ij => Sum.elim (e.pos ij.1) (f.pos ij.2) }

@[simp] lemma fits_all (s : V → Bool) : Fits (allPos V) s ↔ full s := by
  simp [Fits, allPos, full]

@[simp] lemma fits_skip (s : V → Bool) : Fits (skip V) s := by
  simp [Fits, skip]

@[simp] lemma fits_none (s : V → Bool) : ¬Fits (nonePos V) s := by
  rintro ⟨i, _⟩
  exact Empty.elim i

@[simp] lemma fits_either (e f : Fam V) (s : V → Bool) :
    Fits (either e f) s ↔ Fits e s ∨ Fits f s := by
  constructor
  · rintro ⟨i | j, h⟩
    · exact .inl ⟨i, h⟩
    · exact .inr ⟨j, h⟩
  · rintro (⟨i, h⟩ | ⟨j, h⟩)
    · exact ⟨Sum.inl i, h⟩
    · exact ⟨Sum.inr j, h⟩

lemma fits_join (e : Fam V) (f : Fam W) (s : V ⊕ W → Bool) :
    Fits (join e f) s ↔ Fits e (s ∘ Sum.inl) ∧ Fits f (s ∘ Sum.inr) := by
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    exact ⟨⟨i, fun v => h (.inl v)⟩, ⟨j, fun w => h (.inr w)⟩⟩
  · rintro ⟨⟨i, h⟩, ⟨j, k⟩⟩
    refine ⟨(i, j), ?_⟩
    rintro (v | w)
    · exact h v
    · exact k w

@[simp] lemma fits_cut (e : Fam V) (f : Fam W) (s : V → Bool) (t : W → Bool) :
    Fits (join e f) (Sum.elim s t) ↔ Fits e s ∧ Fits f t :=
  fits_join _ _ _

lemma flipSplit [Fintype V] [Fintype W] (f : (V ⊕ W → Bool) → ℤ) :
    alt f = alt (fun z : W → Bool => alt (fun y : V → Bool =>
      f (Sum.elim y z))) := by
  rw [alt_split, exchange]

lemma rotate [Fintype U] [Fintype V] [Fintype W]
    (f : (U ⊕ V ⊕ W → Bool) → ℤ) :
    alt f = alt (fun z : W → Bool => alt (fun y : V → Bool =>
      alt (fun x : U → Bool => f (Sum.elim x (Sum.elim y z))))) := by
  rw [flipSplit, flipSplit]

/-- First `λ` in the distinguished block `V`, or entirely in the tail `W`. -/
def plain (V : Type) (b q : Fam W) : Fam (V ⊕ W) :=
  either (join (allPos V) b) (join (skip V) q)

/-- Prefix `α` in `U`, in `V`, or already in the tail `W`. -/
def padded (U : Type) (e : Fam V) (b q p : Fam W) : Fam (U ⊕ V ⊕ W) :=
  either (join (allPos U) (plain V b q))
    (join (skip U) (either (join e q) (join (skip V) p)))

/-- Core single-block evaluation for `either (join e q) (join (skip V) p)`. -/
lemma alt_inner_step [Fintype V] [Nonempty V] (e : Fam V) (hq hp : Prop) (hsub : hp → hq) :
    alt (fun y : V → Bool => ind (¬(Fits e y ∧ hq ∨ hp))) =
      EZ e * (ind (¬hp) - ind (¬hq)) := by
  by_cases bp : hp
  · have bq : hq := hsub bp
    simp [bp, bq, alt_const, ind]
  · by_cases bq : hq
    · rw [dual]
      have h1 : (fun y : V → Bool => ind (¬(Fits e y ∧ hq ∨ hp))) =
          fun y => ind (¬Fits e y) := by
        funext y
        by_cases hy : Fits e y <;> simp [ind, hy, bp, bq]
      rw [h1]
      simp [ind, bp, bq]
    · simp [bp, bq, alt_const, ind]

/-- Exact one-block step identity for `either (join e q) (join (skip V) p)`. -/
theorem EZ_inner_step [Fintype V] [Nonempty V] [Fintype W]
    (e : Fam V) (q p : Fam W) (suffix : ∀ s, Fits p s → Fits q s) :
    EZ (either (join e q) (join (skip V) p)) = EZ e * (EZ p - EZ q) := by
  rw [dual, flipSplit]
  have hinner : ∀ z : W → Bool,
      alt (fun y : V → Bool => ind (¬Fits (either (join e q) (join (skip V) p)) (Sum.elim y z))) =
        EZ e * (ind (¬Fits p z) - ind (¬Fits q z)) := by
    intro z
    simp only [fits_either, fits_cut, fits_skip, true_and]
    exact alt_inner_step e (Fits q z) (Fits p z) (suffix z)
  simp_rw [hinner]
  rw [alt_mul_left, alt_sub, ← dual, ← dual]

/-- Exact one-block recurrence for `plain V b q` when `Fits q s → Fits b s`. -/
theorem EZ_plain_step [Fintype V] [Nonempty V] [Fintype W]
    (b q : Fam W) (hbq : ∀ s, Fits q s → Fits b s) :
    EZ (plain V b q) = EZ b - EZ q := by
  rw [dual, flipSplit]
  have hinner : ∀ z : W → Bool,
      alt (fun y : V → Bool => ind (¬Fits (plain V b q) (Sum.elim y z))) =
        ind (¬Fits b z) - ind (¬Fits q z) := by
    intro z
    simp only [plain, fits_either, fits_cut, fits_all, fits_skip, true_and]
    exact marginal (V := V) (Fits b z) (Fits q z) (hbq z)
  simp_rw [hinner]
  rw [alt_sub, ← dual, ← dual]

/-- Generalized two-block cancellation identity for finite `U, V, W` with `U, V` nonempty,
arbitrary (possibly nonzero) `EZ e`, and `∀ s, Fits p s → Fits q s`. -/
theorem cancellation_general (U : Type) [Fintype U] [Nonempty U]
    [Fintype V] [Nonempty V] [Fintype W] (e : Fam V) (b q p : Fam W)
    (suffix : ∀ s, Fits p s → Fits q s) :
    EZ (padded U e b q p) - EZ (plain V b q) = EZ e * (EZ q - EZ p) := by
  rw [dual (padded U e b q p), dual (plain V b q), rotate, flipSplit (V := V) (W := W)]
  have hstep : ∀ z : W → Bool,
      alt (fun y : V → Bool =>
        alt (fun x : U → Bool =>
          ind (¬Fits (padded U e b q p) (Sum.elim x (Sum.elim y z))))) =
      alt (fun y : V → Bool => ind (¬Fits (plain V b q) (Sum.elim y z))) -
        EZ e * (ind (¬Fits p z) - ind (¬Fits q z)) := by
    intro z
    have sub (y : V → Bool) :
        (Fits e y ∧ Fits q z ∨ Fits p z) → Fits (plain V b q) (Sum.elim y z) := by
      simp only [plain, fits_either, fits_cut, fits_skip, true_and, fits_all]
      rintro (⟨_, h⟩ | h)
      · exact .inr h
      · exact .inr (suffix z h)
    simp only [padded, fits_either, fits_cut, fits_all, fits_skip, true_and]
    simp_rw [fun y => marginal (V := U) _ _ (sub y)]
    rw [alt_sub]
    congr 1
    exact alt_inner_step e (Fits q z) (Fits p z) (suffix z)
  simp_rw [hstep]
  rw [alt_sub, alt_mul_left, alt_sub, ← dual, ← dual]
  ring

/-- Prefix-block rigidity: for nonempty finite types `U` and `W` and any family `q : Fam W`
(whose index type may be empty), prepending a mandatory full block `U` preserves `EZ`. -/
theorem EZ_prepend_full [Fintype U] [Nonempty U] [Fintype W] [Nonempty W] (q : Fam W) :
    EZ (join (allPos U) q) = EZ q := by
  rw [dual, dual, flipSplit]
  have hinner : ∀ z : W → Bool,
      alt (fun x : U → Bool => ind (¬Fits (join (allPos U) q) (Sum.elim x z))) =
        ind (¬Fits q z) - ind (¬False) := by
    intro z
    simp only [fits_cut, fits_all]
    simpa [or_false] using marginal (V := U) (Fits q z) False False.elim
  simp_rw [hinner]
  rw [alt_sub, alt_const, sub_zero]

end SmithConjecture35.Abstract
