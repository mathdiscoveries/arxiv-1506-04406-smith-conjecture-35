# `SmithConjecture35` (Lean 4 Formalization)

Pure-kernel Lean `v4.35.0` + Mathlib `v4.35.0` formalization resolving Conjecture 35 of Jason P. Smith (*A Formula for the Möbius function of the Permutation Poset Based on a Topological Decomposition*, `arXiv:1506.04406v3`, p. 16).

## Compared Declarations (6 of 6: 3 Main Theorems and 3 Supporting Results)

All 6 compared declarations listed in `comparator.json` (3 main theorems and 3 supporting results) are proved unconditionally in `Solution.lean` and `SmithConjecture35/` with zero `sorry` in `Solution.lean` and the proved library, zero `native_decide`, zero external Lean barriers, and standard Lean axioms `{propext, Classical.choice, Quot.sound}` only (`Challenge.lean` intentionally holds 6 Palomar Comparator `sorry` placeholders):

### Main Theorems (3)

1. `SmithConjecture35.two_block_cancellation` — two-block cancellation identity: for sum-indecomposable `α`, sum-indecomposable `λ` with `|λ| ≥ 2`, and arbitrary (possibly empty) `β, π`, putting `q = λ ⊕ β` and `p = α ⊕ q` gives `EZ(p, α ⊕ (λ ⊕ π)) - EZ(q, λ ⊕ π) = EZ(α, λ) * (EZ(q, π) - EZ(p, π))`.
2. `SmithConjecture35.smith_conjecture_35` — Conjecture 35 (`arXiv:1506.04406v3`, p. 16): for sum-indecomposable `α, λ` with `EZ(α, λ) = 0` and all positive `m, n ≥ 1` (covering both `|λ| ≥ 2` and the `|λ| = 1` singleton case, and both `m ≤ n` and `m > n`), `EZ(α ⊕ λ^m, α ⊕ λ^n) = EZ(λ^m, λ^n)`.
3. `SmithConjecture35.permEZ_power_polynomial` — exact closed-form polynomial formula in `EZ(α, λ)` for sum-indecomposable `α, λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`: `EZ(α ⊕ λ^m, α ⊕ λ^n) = ∑_{k=0}^{n-m} (-1)^{n-m+1-k} C(n - 1 - k, m - 1) EZ(α, λ)^k`.

### Supporting Results (3)

4. `SmithConjecture35.smith_prop_32` — re-proof of Smith's Proposition 32 formula: for sum-indecomposable `λ` with `|λ| ≥ 2` and `1 ≤ m ≤ n`, `EZ(λ^m, λ^n) = (-1)^{n-m+1} C(n - 1, m - 1)` (Smith prints the exponent as `n-m-1`, which has the same parity).
5. `SmithConjecture35.position_avoidance_dual` — position-avoidance dual rewriting `permEZ σ π` as `∑ (-1)^|Fin n \ U|` over subsets `U ⊆ Fin n` containing no rightmost support of `σ` in `π`.
6. `SmithConjecture35.isSumIndecomposable_iff_no_directSum` — scaffolding lemma giving the equivalence between `IsSumIndecomposable π` and `n > 0` together with non-decomposability (up to `Fin.cast`) as a direct sum of two nonempty permutations.

## Package Layout

- `Challenge.lean` — standalone statement-first Palomar specification (7 pure term-mode definitions verbatim as in `SmithConjecture35/Defs.lean`, plus all 6 compared declaration signatures with intentional Palomar Comparator `sorry` placeholders).
- `Solution.lean` — Palomar Comparator solution module re-exporting `SmithConjecture35`.
- `SmithConjecture35.lean` — root library barrel (`Defs`, `Abstract`, `PermPoset`, `Main`).
- `SmithConjecture35/Defs.lean` — 7 specification definitions (`directSum`, `permPow`, `IsSumIndecomposable`, `AdjStep`, `IsRightmostSupport`, `rightmostSupports`, `permEZ`), verbatim as in `Challenge.lean`.
- `SmithConjecture35/Abstract.lean` — finite-family signed-cover dual, two-block cancellation for arbitrary `EZ e`, one-block recurrences, and prefix-block rigidity.
- `SmithConjecture35/PermPoset.lean` — permutation-poset bridge connecting `permEZ` to `Abstract.EZ`, direct-sum characterization, non-straddling of indecomposable occurrences, non-crossing of `AdjStep`, and exact `Fits` decompositions for both `|λ| ≥ 2` and `|λ| = 1`.
- `SmithConjecture35/Main.lean` — proofs of all 6 compared declarations (3 main theorems and 3 supporting results).
- `SmithConjecture35/Sanity.lean` — 6 kernel-bound hypothesis-satisfiability checks (4 conditional witnesses including the nontrivial `EZ(21, 2413) = 0` pair with 3 covering rightmost supports, and 2 binder-inhabitation checks for the unconditional results), plus 14 affirmative/negative calibration tests covering all 7 specification definitions.
- `SmithConjecture35/Verify.lean` — `#print axioms` audit covering 74 explicitly listed theorems and lemmas, all the public ones declared in `Abstract.lean`, `PermPoset.lean` and `Main.lean` (including all 6 compared declarations).
- `SmithConjecture35/axioms.out` — recorded output of `Verify.lean`.
- `SmithConjecture35/receipt.json` — record of the Lean check: file digests, kernel statements, and the axiom, `Sanity.lean` and fidelity-record results.
- `SmithConjecture35/fidelity.json` — statement-fidelity record by AI systems.
- `SmithConjecture35/BARRIERS.md` — external Lean barrier log (`0` barriers).
- Companion write-up and archive: <https://mathdiscoveries.org/results/arxiv-1506-04406-smith-conjecture-35>.

## Build & Verification

```bash
lake build
lake build SmithConjecture35.Sanity
lake env lean SmithConjecture35/Verify.lean
```

## Prior Work and Antecedents

- J. P. Smith, *A Formula for the Möbius function of the Permutation Poset Based on a Topological Decomposition*, `arXiv:1506.04406v3` (revised 22 May 2017, read in full from PDF and LaTeX source): Definitions 1, 3, 6, 8, displayed definition of `EZ` (p. 8), Theorem 19, Definition 26, Proposition 27, Definition 28, Propositions 32–34, and Conjecture 35 (p. 16). In v1 and v2 the number 35 labels a different conjecture.
- J. P. Smith, *On the Möbius Function and Topology of the Permutation Poset*, PhD thesis, University of Strathclyde (2015), `doi:10.48730/vddr-1818` (open-access Strathclyde STAX PDF read directly: contains Definition 101 and Proposition 102 (Definition 26 and Proposition 27 of `arXiv:1506.04406v3`), Proposition 107 (Proposition 32 there, with the same proof), Proposition 108, and Conjecture 110, whereas Conjecture 35 is introduced in `arXiv:1506.04406v3`).
- J. P. Smith, *A Formula for the Möbius Function of the Permutation Poset Based on a Topological Decomposition*, *DMTCS Proceedings* vol. BC, 28th FPSAC (2016), 1099–1110, `doi:10.46298/dmtcs.6376` (DOI record dated 2020; open-access PDF read directly).
- E. Steingrímsson and B. E. Tenner, *The Möbius function of the permutation pattern poset*, *Journal of Combinatorics* **1** (2010), no. 1, 39–52, `arXiv:0902.4011v3`, `doi:10.4310/JOC.2010.v1.n1.a3` (open-access `arXiv:0902.4011v3` read directly).
- P. R. W. McNamara and E. Steingrímsson, *On the topology of the permutation pattern poset*, *Journal of Combinatorial Theory, Series A* **134** (2015), 1–35, `arXiv:1305.5569v2`, `doi:10.1016/j.jcta.2015.02.009` (open-access `arXiv:1305.5569v2` read directly).
- J. P. Smith, *On the Möbius Function and Topology of General Pattern Posets*, `arXiv:1705.08676v2` (revised 7 June 2018; open-access PDF read directly).
- R. Brignall and D. Marchant, *The Möbius function of permutations with an indecomposable lower bound*, *Discrete Mathematics* **341** (2018), no. 5, 1380–1391, `arXiv:1710.03122v2`, `doi:10.1016/j.disc.2018.02.012` (open-access `arXiv:1710.03122v2` read directly).
- D. Marchant, *On the Möbius function of permutations under the pattern containment order*, PhD thesis, The Open University (2020), `arXiv:2012.13795v1`, `doi:10.21954/ou.ro.00011477` (the section of the source TeX that surveys Smith's `EZ` formula was read directly; it does not resolve Conjecture 35).

No prior proof or settlement of Conjecture 35 was found in the searches logged.
- Alexander Burstein, Vit Jelinek, Eva Jelinkova, Einar Steingrimsson, "The Moebius function of separable and decomposable permutations" ([arXiv:1102.1611](https://arxiv.org/abs/1102.1611)).
- Jason P. Smith, Henning Ulfarsson, "The Poset of Mesh Patterns" ([arXiv:1802.08672](https://arxiv.org/abs/1802.08672)).
- Jason P. Smith, "The poset of graphs ordered by induced containment" ([arXiv:1806.01821](https://arxiv.org/abs/1806.01821)).
- Robert Brignall, David Marchant, "Intervals of permutations and the principal Möbius function" ([arXiv:1806.10362](https://arxiv.org/abs/1806.10362)).
- Vít Jelínek, Ida Kantor, Jan Kynčl, Martin Tancer, "On the growth of the Möbius function of permutations" ([arXiv:1809.05774](https://arxiv.org/abs/1809.05774)).
- Robert Brignall, Vít Jelínek, Jan Kynčl, David Marchant, "Zeros of the Möbius function of permutations" ([arXiv:1810.05449](https://arxiv.org/abs/1810.05449)).
- David Marchant, "2413-balloon permutations and the growth of the Möbius function" ([arXiv:1812.05064](https://arxiv.org/abs/1812.05064)).
- J. P. Smith, *A Formula for the Möbius function of the Permutation Poset Based on a Topological Decomposition*, `arXiv:1506.04406v3` (revised 22 May 2017, read in full from PDF and LaTeX source): Definitions 1, 3, 6, 8, displayed definition of `EZ` (p. 8), Theorem 19, Definition 26, Proposition 27, Definition 28, Propositions 32–34, and Conjecture 35 (p. 16). In v1 and v2 the number 35 labels a different conjecture ([doi:10.1016/j.aam.2017.06.002](https://doi.org/10.1016/j.aam.2017.06.002)).
- Sergi Elizalde, Peter R. W. Mcnamara, "On intervals of the consecutive pattern poset" ([doi:10.46298/dmtcs.6380](https://doi.org/10.46298/dmtcs.6380)).

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
