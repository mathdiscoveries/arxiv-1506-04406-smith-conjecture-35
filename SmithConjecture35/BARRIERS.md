# External Lean Barriers (`SmithConjecture35`)

**Count:** `0` external Lean barriers.

All 6 compared declarations (3 main theorems: the two-block cancellation identity `two_block_cancellation`, Smith's Conjecture 35 `smith_conjecture_35` for all positive exponents `m, n ≥ 1` covering both `|λ| ≥ 2` and `|λ| = 1`, and the closed-form polynomial formula `permEZ_power_polynomial` in `EZ(α, λ)`; plus 3 supporting results: Smith's Proposition 32 `smith_prop_32`, the position-avoidance dual `position_avoidance_dual`, and the direct-sum characterization `isSumIndecomposable_iff_no_directSum`) are proved unconditionally in pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and axioms restricted to `{propext, Classical.choice, Quot.sound}` only.

## Primary-Source Scope and Historical Antecedents

- **Primary target preprint (`arXiv:1506.04406v3`, revised 22 May 2017):** J. P. Smith, *A Formula for the Möbius Function of the Permutation Poset Based on a Topological Decomposition* (open-access PDF and LaTeX source read in full: Definitions 1, 3, 6, 8, displayed definition of `EZ` on p. 8, Theorem 19, Definition 26, Proposition 27, Definition 28, Propositions 32–34, and Conjecture 35 on p. 16). The paywalled print edition (*Advances in Applied Mathematics* **91** (2017), 98–114) was not read directly.
- **Primary doctoral-thesis antecedent (`doi:10.48730/vddr-1818`, University of Strathclyde, 2015):** J. P. Smith, *On the Möbius Function and Topology of the Permutation Poset* (open-access Strathclyde STAX PDF read directly). Contains Definition 101 and Proposition 102 (p. 111, matching Definition 26 and Proposition 27 of `arXiv:1506.04406v3`), Proposition 107 (p. 115, matching Proposition 32), the earlier unrestricted component-addition statement Proposition 108 (p. 115, distinct from the corrected single-interval Proposition 33 and vanishing-`EZ` Conjecture 35 formulated in `arXiv:1506.04406v3`), and multi-block Conjecture 110 (p. 118); Conjecture 35 itself does not appear in the thesis.
- **FPSAC 2016 proceedings companion (`doi:10.46298/dmtcs.6376`, DMTCS 2020):** J. P. Smith, *A Formula for the Möbius Function of the Permutation Poset Based on a Topological Decomposition* (diamond open-access PDF read directly; presents the two-term Möbius formula and multi-block Conjecture 28 rather than Conjecture 35).

These historical antecedents introduce zero external Lean axioms, hypotheses, or barriers.
