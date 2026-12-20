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

/-!
# Specification Definitions for `SmithConjecture35`

Verbatim definitions matching `Challenge.lean` for permutations, direct sums, iterated powers,
sum-indecomposability, adjacency steps, rightmost supports, and Smith's `EZ` invariant
(`arXiv:1506.04406v3`, Definitions 1, 3, 6, 8, p. 8, and Definition 28).
-/

@[expose] public section

open scoped Classical

namespace SmithConjecture35

/-- Direct sum `σ ⊕ τ` of permutations `σ ∈ S_m` and `τ ∈ S_n`. -/
def directSum {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

/-- Iterated direct-sum power `π^k` of a permutation `π ∈ S_l`. -/
def permPow {l : ℕ} (π : Equiv.Perm (Fin l)) : (k : ℕ) → Equiv.Perm (Fin (l * k))
  | 0 => Equiv.refl (Fin 0)
  | k + 1 => directSum (permPow π k) π

/-- A permutation `π ∈ S_n` is sum-indecomposable if `n > 0` and no proper nonempty prefix
`{0, ..., r - 1}` is mapped into itself by `π`. -/
def IsSumIndecomposable {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  0 < n ∧ ∀ r : ℕ, 0 < r → r < n → ∃ i : Fin n, i.1 < r ∧ r ≤ (π i).1

/-- Consecutive positions `i, j` with `j = i + 1` form an adjacency step in `π` when their
values differ by `±1`. Because `π` is injective, connected components of `AdjStep π` are
maximal consecutive `+1` or `-1` runs (Smith Definition 1 adjacencies). -/
def AdjStep {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i.1 + 1 = j.1 ∧ ((π i).1 + 1 = (π j).1 ∨ (π j).1 + 1 = (π i).1)

/-- `S ⊆ Fin n` is the support of a rightmost occurrence of `σ` in `π`: it is the image of an
order-preserving occurrence of `σ` in `π` and forms a suffix of every adjacency run of `π`
(upward-closed under `AdjStep π`, matching Smith Definitions 3, 6, 8). -/
def IsRightmostSupport {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) : Prop :=
  (∃ f : Fin k → Fin n,
    (∀ a b : Fin k, a < b → f a < f b) ∧
    (∀ a b : Fin k, σ a < σ b ↔ π (f a) < π (f b)) ∧
    (∀ x : Fin n, x ∈ S ↔ ∃ a : Fin k, f a = x)) ∧
  (∀ i j : Fin n, AdjStep π i j → i ∈ S → j ∈ S)

/-- The finite set `E(σ, π)` of rightmost supports of `σ` in `π`. -/
noncomputable def rightmostSupports {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (π : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (fun S => IsRightmostSupport σ π S)

/-- Smith's invariant `EZ(σ, π) = ∑ (-1)^|C|` over subfamilies `C ⊆ E(σ, π)` covering `Fin n`
(Smith `arXiv:1506.04406v3`, p. 8; for `n = 0` and `k > 0`, `C = ∅` gives `1`). -/
noncomputable def permEZ {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ C ∈ (rightmostSupports σ π).powerset.filter
      (fun C => ∀ x : Fin n, ∃ S ∈ C, x ∈ S),
    (-1 : ℤ) ^ C.card

end SmithConjecture35
