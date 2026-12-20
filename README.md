# `SmithConjecture35` (Lean 4 Formalization)

Pure-kernel Lean `v4.35.0` + Mathlib `v4.35.0` formalization resolving Conjecture 35 of Jason P. Smith (*A Formula for the Möbius Function of the Permutation Poset Based on a Topological Decomposition*, `arXiv:1506.04406v3`, p. 16).

## Compared Declarations (6 of 6: 3 Main Theorems and 3 Supporting Results)

All 6 compared declarations listed in `comparator.json` (3 main theorems and 3 supporting results) are proved unconditionally in `Solution.lean` and `SmithConjecture35/` with zero `sorry` in `Solution.lean` and the proved library, zero `native_decide`, zero external Lean barriers, and standard Lean axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` intentionally holds 6 Palomar Comparator `sorry` placeholders):

### Main Theorems (3)

1. `SmithConjecture35.two_block_cancellation` — stronger two-block cancellation identity: for sum-indecomposable `α`, sum-indecomposable `λ` with `|λ| ≥ 2`, and arbitrary (possibly empty) `β, π`, putting `q = λ ⊕ β` and `p = α ⊕ q` gives `EZ(p, α ⊕ (λ ⊕ π)) - EZ(q, λ ⊕ π) = EZ(α, λ) * (EZ(q, π) - EZ(p, π))`.
2. `SmithConjecture35.smith_conjecture_35` — Conjecture 35 (`arXiv:1506.04406v3`, p. 16): for sum-indecomposable `α, λ` with `EZ(α, λ) = 0` and all positive `m, n ≥ 1` (covering both `|λ| ≥ 2` and the `|λ| = 1` singleton case, and both `m ≤ n` and `m > n`), `EZ(α ⊕ λ^m, α ⊕ λ^n) = EZ(λ^m, λ^n)`.
3. `SmithConjecture35.permEZ_power_polynomial` — exact closed-form polynomial formula in `EZ(α, λ)` for sum-indecomposable `α, λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`: `EZ(α ⊕ λ^m, α ⊕ λ^n) = ∑_{k=0}^{n-m} (-1)^{n-m+1-k} C(n - 1 - k, m - 1) EZ(α, λ)^k`.

### Supporting Results (3)

4. `SmithConjecture35.smith_prop_32` — re-proof of Smith's Proposition 32 formula: for sum-indecomposable `λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`, `EZ(λ^m, λ^n) = (-1)^{n-m+1} C(n - 1, m - 1)`.
5. `SmithConjecture35.position_avoidance_dual` — position-avoidance dual rewriting `permEZ σ π` as `∑ (-1)^|Fin n \ U|` over subsets `U ⊆ Fin n` containing no rightmost support of `σ` in `π`.
6. `SmithConjecture35.isSumIndecomposable_iff_no_directSum` — scaffolding lemma giving the equivalence between `IsSumIndecomposable π` and non-decomposability as a direct sum of two nonempty permutations.

## Package Layout

- `Challenge.lean` — standalone statement-first Palomar specification (7 pure term-mode definitions verbatim as in `SmithConjecture35/Defs.lean`, plus all 6 compared declaration signatures with intentional Palomar Comparator `sorry` placeholders).
- `Solution.lean` — Palomar Comparator solution module re-exporting `SmithConjecture35`.
- `SmithConjecture35.lean` — root library barrel (`Defs`, `Abstract`, `PermPoset`, `Main`).
- `SmithConjecture35/Defs.lean` — 7 specification definitions (`directSum`, `permPow`, `IsSumIndecomposable`, `AdjStep`, `IsRightmostSupport`, `rightmostSupports`, `permEZ`), verbatim as in `Challenge.lean`.
- `SmithConjecture35/Abstract.lean` — finite-family signed-cover dual, generalized nonzero-`EZ e` two-block cancellation, one-block recurrences, and prefix-block rigidity.
- `SmithConjecture35/PermPoset.lean` — permutation-poset bridge connecting `permEZ` to `Abstract.EZ`, direct-sum characterization, non-straddling of indecomposable occurrences, non-crossing of `AdjStep`, and exact `Fits` decompositions for both `|λ| ≥ 2` and `|λ| = 1`.
- `SmithConjecture35/Main.lean` — proofs of all 6 compared declarations (3 main theorems and 3 supporting results).
- `SmithConjecture35/Sanity.lean` — 6 kernel-bound hypothesis-satisfiability checks (4 conditional witnesses including the nontrivial `EZ(21, 2413) = 0` pair with 3 covering rightmost supports, and 2 binder-inhabitation checks for the unconditional results), plus 14 affirmative/negative calibration tests covering all 7 specification definitions.
- `SmithConjecture35/Verify.lean` — `#print axioms` audit covering all 74 explicitly declared public theorems and lemmas in `SmithConjecture35` (including all 6 compared declarations).
- `SmithConjecture35/BARRIERS.md` — external Lean barrier log (`0` barriers).
- Companion write-up and archive: <https://mathdiscoveries.org/results/arxiv-1506-04406-smith-conjecture-35>.

## Build & Verification

```bash
lake build
lake build SmithConjecture35.Sanity
lake env lean SmithConjecture35/Verify.lean
```

## Prior Work and Antecedents

- J. P. Smith, *A Formula for the Möbius Function of the Permutation Poset Based on a Topological Decomposition*, `arXiv:1506.04406v3` (revised 22 May 2017, read in full from PDF and LaTeX source): Definitions 1, 3, 6, 8, displayed definition of `EZ` (p. 8), Theorem 19, Definition 26, Proposition 27, Definition 28, Propositions 32–34, and Conjecture 35 (p. 16).
- J. P. Smith, *On the Möbius Function and Topology of the Permutation Poset*, PhD thesis, University of Strathclyde (2015), `doi:10.48730/vddr-1818` (open-access Strathclyde STAX PDF read directly: contains Definition 101, Propositions 102, 107, and 108, and Conjecture 110, whereas Conjecture 35 is introduced in `arXiv:1506.04406v3`).
- J. P. Smith, *A Formula for the Möbius Function of the Permutation Poset Based on a Topological Decomposition*, *Discrete Mathematics & Theoretical Computer Science* (FPSAC 2016 Proceedings) (2020), `doi:10.46298/dmtcs.6376` (diamond open-access PDF read directly).
- E. Steingrímsson and B. E. Tenner, *The Möbius function of the permutation pattern poset*, *Journal of Combinatorics* **1** (2010), no. 1, 39–52, `arXiv:0902.4011v3`, `doi:10.4310/JOC.2010.v1.n1.a3` (open-access `arXiv:0902.4011v3` read directly).
- P. R. W. McNamara and E. Steingrímsson, *On the topology of the permutation pattern poset*, *Journal of Combinatorial Theory, Series A* **134** (2015), 1–35, `arXiv:1305.5569v2`, `doi:10.1016/j.jcta.2015.02.009` (open-access `arXiv:1305.5569v2` read directly).
- J. P. Smith, *On the Möbius Function and Topology of General Pattern Posets*, `arXiv:1705.08676v2` (revised 7 June 2018; open-access PDF read directly).
- R. Brignall and D. Marchant, *The Möbius function of permutations with an indecomposable lower bound*, *Discrete Mathematics* **341** (2018), no. 5, 1380–1391, `arXiv:1710.03122v2`, `doi:10.1016/j.disc.2018.02.012` (open-access `arXiv:1710.03122v2` read directly).
- D. Marchant, *On the Möbius function of permutations under the pattern containment order*, PhD thesis, The Open University (2020), `arXiv:2012.13795v1`, `doi:10.21954/ou.ro.00011477` (source TeX audited: surveys Smith's `EZ` formula without resolving Conjecture 35).

No prior proof or settlement of Conjecture 35 was found in the searches logged.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
