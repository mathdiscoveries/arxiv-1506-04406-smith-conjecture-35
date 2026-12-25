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
# Palomar Challenge: Smith's Conjecture 35 and Two-Block Cancellation (`arXiv:1506.04406v3`)

Standalone Lean 4 specification (definitions verbatim as in `SmithConjecture35/Defs.lean`,
matched by `Solution.lean` via `comparator.json`) of Jason P. Smith's permutation-poset
`EZ` invariant and the resolution of Conjecture 35 (`arXiv:1506.04406v3`, p. 16):
- `two_block_cancellation`: the general two-block identity for sum-indecomposable `α, λ` with
  `|λ| ≥ 2` and arbitrary (possibly empty) `β, π`.
- `smith_conjecture_35`: Conjecture 35 for all positive `m, n` (covering both `|λ| ≥ 2` and `|λ| = 1`).
- `permEZ_power_polynomial`: exact closed-form polynomial in `EZ(α, λ)` for sum-indecomposable
  `α, λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`.
- `smith_prop_32`: Smith's Proposition 32 formula for `EZ(λ^m, λ^n)` for sum-indecomposable `λ`
  with `|λ| ≥ 2` and `1 ≤ m ≤ n`.
- `position_avoidance_dual`: the position-avoidance dual for `permEZ`.
- `isSumIndecomposable_iff_no_directSum`: equivalence of `IsSumIndecomposable π` (for `π ∈ S_n`)
  with `n > 0` and non-decomposability as a direct sum of two nonempty permutations.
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
  sorry

/-- **Claim 2 (Smith's Conjecture 35, `arXiv:1506.04406v3`, p. 16):** For any sum-indecomposable
`α, λ` with `EZ(α, λ) = 0` and all positive `m, n ≥ 1` (including both `|λ| ≥ 2` and `|λ| = 1`),
`EZ(α ⊕ λ^m, α ⊕ λ^n) = EZ(λ^m, λ^n)`. -/
theorem smith_conjecture_35 {a l : ℕ}
    (α : Equiv.Perm (Fin a)) (lam : Equiv.Perm (Fin l))
    (hα : IsSumIndecomposable α) (hlam : IsSumIndecomposable lam)
    (hzero : permEZ α lam = 0) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    permEZ (directSum α (permPow lam m)) (directSum α (permPow lam n)) =
      permEZ (permPow lam m) (permPow lam n) := by
  sorry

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
  sorry

/-- **Claim 4 (Smith Proposition 32):** For sum-indecomposable `λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`,
`EZ(λ^m, λ^n) = (-1)^(n - m + 1) * C(n - 1, m - 1)`. -/
theorem smith_prop_32 {l : ℕ}
    (lam : Equiv.Perm (Fin l)) (hlam : IsSumIndecomposable lam) (hl : 2 ≤ l)
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    permEZ (permPow lam m) (permPow lam n) =
      (-1 : ℤ) ^ (n - m + 1) * ((Nat.choose (n - 1) (m - 1) : ℕ) : ℤ) := by
  sorry

/-- **Claim 5 (Position-Avoidance Dual):** For all permutations `σ, π`,
`EZ(σ, π) = ∑ (-1)^|Fin n \ U|` over subsets `U ⊆ Fin n` containing no rightmost support of `σ`. -/
theorem position_avoidance_dual {k n : ℕ}
    (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) :
    permEZ σ π =
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.filter
          (fun U => ∀ S ∈ rightmostSupports σ π, ¬ S ⊆ U),
        (-1 : ℤ) ^ (Finset.univ \ U).card := by
  sorry

/-- **Claim 6 (Direct-Sum Characterization):** A permutation `π ∈ S_n` is sum-indecomposable
if and only if `n > 0` and it is not a direct sum of two nonempty permutations. -/
theorem isSumIndecomposable_iff_no_directSum {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSumIndecomposable π ↔
      0 < n ∧ ¬ ∃ (m k : ℕ) (h : m + k = n) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k)),
        0 < m ∧ 0 < k ∧ ∀ i : Fin (m + k), (π (Fin.cast h i)).1 = (directSum σ τ i).1 := by
  sorry

end SmithConjecture35
