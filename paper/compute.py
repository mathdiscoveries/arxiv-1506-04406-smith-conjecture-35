#!/usr/bin/env python3
"""Hermetic exact computation for Smith's Conjecture 35 and Two-Block Cancellation.

Independently implements Smith's EZ invariant in two ways:
  1. Direct covering-family signed sum over rightmost supports E(sigma, pi).
  2. Position-avoidance dual over avoiding subsets U subseteq V(pi).

Computes and cross-validates:
  - Exhaustive agreement of direct definition vs. position-avoidance dual
    across all permutation pairs of lengths 0..4 (with brute-force powerset
    checks whenever |E| <= 10).
  - Exhaustive census of sum-indecomposable pairs (alpha < lambda) for |lambda| <= 7,
    splitting EZ(alpha, lambda) = 0 according to Smith's Definition 26 into:
    (a) single intervals [alpha, lambda] (every x in [alpha, lambda) has a single
        block; covered by Proposition 33 as stated),
    (b) single-block intervals that are not single (EZ^{alpha,lambda} = empty,
        but some intermediate x in (alpha, lambda) has no single block), and
    (c) nontrivial signed-cancellation pairs (EZ^{alpha,lambda} != empty with
        EZ(alpha, lambda) = 0).
  - Direct verification of Theorem 1 (two-block cancellation), Theorem 2
    (Conjecture 35 across nontrivial EZ=0, |lambda|=1, and m > n cases),
    Theorem 3 (exact polynomial formula spanning all realized values
    EZ in {-3,-2,-1,0,1,2,3}, plus the first-order recurrence and the x = +1
    alternating-zero family), and Proposition 4 (Smith's Proposition 32).
  - Empirical diagnostics for reverse-complement invariance and the unproved
    suffix analogue.
  - Explicit counterexamples demonstrating sharpness of every hypothesis.
"""

from __future__ import annotations

# Standard Library
import itertools
import math
from typing import Dict, List, Tuple

# First Party
from ouropen_emit import Emitter

Perm = Tuple[int, ...]


def direct_sum(p: Perm, q: Perm) -> Perm:
    m = len(p)
    return p + tuple(x + m for x in q)


def perm_pow(lam: Perm, k: int) -> Perm:
    out: Perm = ()
    for _ in range(k):
        out = direct_sum(out, lam)
    return out


def reverse_complement(p: Perm) -> Perm:
    n = len(p)
    return tuple(n - 1 - p[n - 1 - i] for i in range(n))


def is_indecomposable(p: Perm) -> bool:
    n = len(p)
    if n == 0:
        return False
    mx = -1
    for i in range(n - 1):
        if p[i] > mx:
            mx = p[i]
        if mx == i:
            return False
    return True


def rightmost_support_masks(sigma: Perm, pi: Perm) -> List[int]:
    """Bitmasks of all rightmost supports S in E(sigma, pi)."""
    k = len(sigma)
    n = len(pi)
    if k == 0:
        return [0]
    if k > n:
        return []
    step = [abs(pi[i + 1] - pi[i]) == 1 for i in range(n - 1)]
    lt_prev = [[] for _ in range(k)]
    gt_prev = [[] for _ in range(k)]
    for idx in range(k):
        sv = sigma[idx]
        for j in range(idx):
            if sigma[j] < sv:
                lt_prev[idx].append(j)
            else:
                gt_prev[idx].append(j)

    masks: List[int] = []
    chosen = [0] * k

    def backtrack(idx: int, start: int, mask: int) -> None:
        if idx == k:
            for i in range(n - 1):
                if ((mask >> i) & 1) and step[i] and not ((mask >> (i + 1)) & 1):
                    return
            masks.append(mask)
            return
        limit = n - (k - idx) + 1
        for pos in range(start, limit):
            val = pi[pos]
            ok = True
            for j in lt_prev[idx]:
                if not (pi[chosen[j]] < val):
                    ok = False
                    break
            if not ok:
                continue
            for j in gt_prev[idx]:
                if not (pi[chosen[j]] > val):
                    ok = False
                    break
            if not ok:
                continue
            chosen[idx] = pos
            backtrack(idx + 1, pos + 1, mask | (1 << pos))

    backtrack(0, 0, 0)
    return masks


def ez_direct(sigma: Perm, pi: Perm) -> int:
    """Direct definition: sum_{C subseteq E, union C = V} (-1)^|C| via union DP."""
    n = len(pi)
    full = (1 << n) - 1
    supports = rightmost_support_masks(sigma, pi)
    dp: Dict[int, int] = {0: 1}
    for s in supports:
        updates: Dict[int, int] = {}
        for u, val in dp.items():
            nu = u | s
            updates[nu] = updates.get(nu, 0) - val
        for nu, delta in updates.items():
            nv = dp.get(nu, 0) + delta
            if nv == 0:
                dp.pop(nu, None)
            else:
                dp[nu] = nv
    return dp.get(full, 0)


def ez_direct_bruteforce(sigma: Perm, pi: Perm) -> int:
    """Literal powerset enumeration over C subseteq E(sigma, pi)."""
    n = len(pi)
    full = (1 << n) - 1
    supports = rightmost_support_masks(sigma, pi)
    m = len(supports)
    total = 0
    for c_mask in range(1 << m):
        u = 0
        cnt = 0
        for idx in range(m):
            if (c_mask >> idx) & 1:
                u |= supports[idx]
                cnt += 1
        if u == full:
            total += -1 if (cnt & 1) else 1
    return total


def ez_dual(sigma: Perm, pi: Perm) -> int:
    """Position-avoidance dual: sum_{U avoiding} (-1)^{n - |U|}."""
    n = len(pi)
    supports = rightmost_support_masks(sigma, pi)
    supports_sorted = sorted(set(supports), key=lambda m: m.bit_count())
    minimal: List[int] = []
    for s in supports_sorted:
        if not any((m & s) == m for m in minimal):
            minimal.append(s)
    total = 0
    for u in range(1 << n):
        if any((s & u) == s for s in minimal):
            continue
        comp = n - u.bit_count()
        total += -1 if (comp & 1) else 1
    return total


def ez_has_cover(sigma: Perm, pi: Perm) -> bool:
    """True iff union of E(sigma, pi) equals V(pi)."""
    n = len(pi)
    full = (1 << n) - 1
    u = 0
    for s in rightmost_support_masks(sigma, pi):
        u |= s
    return u == full


def standardize(seq: Tuple[int, ...]) -> Perm:
    """Standardize a tuple of distinct integers to a 0-indexed permutation."""
    order = {v: i for i, v in enumerate(sorted(seq))}
    return tuple(order[v] for v in seq)


def strict_subperms(p: Perm) -> set[Perm]:
    """All nonempty permutations x strictly below p in the pattern poset."""
    n = len(p)
    out: set[Perm] = set()
    for mask in range(1, (1 << n) - 1):
        seq = tuple(p[i] for i in range(n) if (mask >> i) & 1)
        out.add(standardize(seq))
    return out


def poly_formula(ez_al: int, m: int, n: int) -> int:
    total = 0
    for k in range(n - m + 1):
        sign = -1 if ((n - m + 1 - k) & 1) else 1
        total += sign * math.comb(n - 1 - k, m - 1) * (ez_al ** k)
    return total


def prop32_formula(m: int, n: int) -> int:
    sign = -1 if ((n - m + 1) & 1) else 1
    return sign * math.comb(n - 1, m - 1)


def perm_str(p: Perm) -> str:
    if not p:
        return r"\emptyset"
    return "".join(str(x + 1) for x in p)


def main() -> None:
    em = Emitter()

    all_perms_by_len: Dict[int, List[Perm]] = {
        k: list(itertools.permutations(range(k))) for k in range(8)
    }
    indec_by_len: Dict[int, List[Perm]] = {
        k: [p for p in all_perms_by_len[k] if is_indecomposable(p)]
        for k in range(1, 8)
    }

    # 1. Exhaustive direct-vs-dual and reverse-complement cross-check (lengths 0..4).
    dual_exhaustive_pairs = 0
    dual_mismatches = 0
    rc_mismatches = 0
    for ks in range(5):
        for kp in range(5):
            for s in all_perms_by_len[ks]:
                for p in all_perms_by_len[kp]:
                    v_dp = ez_direct(s, p)
                    v_du = ez_dual(s, p)
                    if v_dp != v_du:
                        dual_mismatches += 1
                    if len(rightmost_support_masks(s, p)) <= 10:
                        if ez_direct_bruteforce(s, p) != v_dp:
                            dual_mismatches += 1
                    if ez_direct(reverse_complement(s), reverse_complement(p)) != v_dp:
                        rc_mismatches += 1
                    dual_exhaustive_pairs += 1
    em.check(
        "dual_exhaustive_agreement",
        dual_mismatches == 0,
        f"0 mismatches across {dual_exhaustive_pairs} pairs of length <= 4",
    )
    em.check(
        "rc_invariance_le4",
        rc_mismatches == 0,
        f"0 reverse-complement mismatches across {dual_exhaustive_pairs} pairs of length <= 4",
    )

    # 2. Smith Example 9 ([132, 413265]) and smallest nontrivial pair (21, 2413).
    ex9_supports = rightmost_support_masks((0, 2, 1), (3, 0, 2, 1, 5, 4))
    ex9_ez = ez_direct((0, 2, 1), (3, 0, 2, 1, 5, 4))
    em.check(
        "smith_example_9",
        len(ex9_supports) == 4 and ex9_ez == 0 and ez_dual((0, 2, 1), (3, 0, 2, 1, 5, 4)) == 0,
        "Smith Example 9: |E(132,413265)| = 4, EZ = 0",
    )

    p21 = (1, 0)
    p2413 = (1, 3, 0, 2)
    w_supports = rightmost_support_masks(p21, p2413)
    em.check(
        "witness_21_2413",
        len(w_supports) == 3
        and ez_direct_bruteforce(p21, p2413) == 0
        and ez_dual(p21, p2413) == 0
        and ez_has_cover(p21, p2413),
        "Smallest nontrivial pair (21, 2413): 3 rightmost supports, EZ = 0, nonempty cover",
    )

    # 3. Exhaustive census of sum-indecomposable pairs (alpha < lambda) for |lambda| <= 7.
    # Precompute all nonempty pattern subpermutations for lengths 1..6 to test
    # Smith's Definition 26 ("single interval") exactly and cheaply.
    subperms_by_perm: Dict[Perm, set[Perm]] = {}
    for k in range(1, 7):
        for p in all_perms_by_len[k]:
            s = strict_subperms(p)
            s.add(p)
            subperms_by_perm[p] = s

    census_by_len: Dict[int, Dict[str, int]] = {}
    ez_value_hist: Dict[int, int] = {}
    ez_value_hist_le6: Dict[int, int] = {}
    total_indec_pairs_le7 = 0
    total_ez0_pairs_le7 = 0
    total_single_block_ez0_le7 = 0
    total_single_def26_le7 = 0
    total_sb_not_single_le7 = 0
    total_nontrivial_ez0_le7 = 0
    high_mag_examples: Dict[int, Tuple[Perm, Perm]] = {}

    for l_len in range(2, 8):
        row = {
            "indec_count": len(indec_by_len[l_len]),
            "pairs_alpha_lt_lam": 0,
            "ez0_total": 0,
            "ez0_single_block": 0,
            "ez0_single_def26": 0,
            "ez0_sb_not_single": 0,
            "ez0_nontrivial": 0,
            "ez0_beyond_prop33": 0,
            "ez_nonzero": 0,
        }
        for lam in indec_by_len[l_len]:
            strict_below = strict_subperms(lam)
            non_sb_below = [x for x in strict_below if ez_has_cover(x, lam)]
            non_sb_set = set(non_sb_below)
            for a_len in range(1, l_len):
                for alpha in indec_by_len[a_len]:
                    if alpha not in strict_below:
                        continue
                    row["pairs_alpha_lt_lam"] += 1
                    total_indec_pairs_le7 += 1
                    if alpha not in non_sb_set:
                        val = 0
                        row["ez0_total"] += 1
                        row["ez0_single_block"] += 1
                        total_ez0_pairs_le7 += 1
                        total_single_block_ez0_le7 += 1
                        is_single = not any(
                            alpha in subperms_by_perm[x] for x in non_sb_below
                        )
                        if is_single:
                            row["ez0_single_def26"] += 1
                            total_single_def26_le7 += 1
                        else:
                            row["ez0_sb_not_single"] += 1
                            row["ez0_beyond_prop33"] += 1
                            total_sb_not_single_le7 += 1
                    else:
                        val = ez_dual(alpha, lam)
                        if val == 0:
                            row["ez0_total"] += 1
                            row["ez0_nontrivial"] += 1
                            row["ez0_beyond_prop33"] += 1
                            total_ez0_pairs_le7 += 1
                            total_nontrivial_ez0_le7 += 1
                        else:
                            row["ez_nonzero"] += 1
                            if val not in high_mag_examples:
                                high_mag_examples[val] = (alpha, lam)
                    ez_value_hist[val] = ez_value_hist.get(val, 0) + 1
                    if l_len <= 6:
                        ez_value_hist_le6[val] = ez_value_hist_le6.get(val, 0) + 1
        census_by_len[l_len] = row

    total_beyond_prop33_ez0_le7 = total_sb_not_single_le7 + total_nontrivial_ez0_le7
    total_indec_pairs_le6 = sum(
        census_by_len[k]["pairs_alpha_lt_lam"] for k in range(2, 7)
    )
    total_ez0_pairs_le6 = sum(census_by_len[k]["ez0_total"] for k in range(2, 7))
    total_single_def26_le6 = sum(
        census_by_len[k]["ez0_single_def26"] for k in range(2, 7)
    )
    total_sb_not_single_le6 = sum(
        census_by_len[k]["ez0_sb_not_single"] for k in range(2, 7)
    )
    total_nontrivial_ez0_le6 = sum(
        census_by_len[k]["ez0_nontrivial"] for k in range(2, 7)
    )
    total_beyond_prop33_ez0_le6 = total_sb_not_single_le6 + total_nontrivial_ez0_le6
    total_nonzero_le7 = total_indec_pairs_le7 - total_ez0_pairs_le7
    total_neg_le7 = sum(v for k, v in ez_value_hist.items() if k < 0)
    total_pos_le7 = sum(v for k, v in ez_value_hist.items() if k > 0)
    total_neg_le6 = sum(v for k, v in ez_value_hist_le6.items() if k < 0)
    total_pos_le6 = sum(v for k, v in ez_value_hist_le6.items() if k > 0)

    em.check(
        "census_def26_partition",
        all(
            r["ez0_single_def26"] + r["ez0_sb_not_single"] == r["ez0_single_block"]
            and r["ez0_single_block"] + r["ez0_nontrivial"] == r["ez0_total"]
            and r["ez0_single_def26"] + r["ez0_beyond_prop33"] == r["ez0_total"]
            and r["ez0_total"] + r["ez_nonzero"] == r["pairs_alpha_lt_lam"]
            for r in census_by_len.values()
        )
        and total_single_def26_le7 + total_sb_not_single_le7 == total_single_block_ez0_le7
        and total_single_def26_le7 + total_beyond_prop33_ez0_le7 == total_ez0_pairs_le7
        and set(ez_value_hist.keys()) == {-3, -2, -1, 0, 1, 2, 3},
        (
            f"Definition 26 split verified up to |lambda|<=7: "
            f"{total_single_def26_le7} single + {total_sb_not_single_le7} SB-not-single + "
            f"{total_nontrivial_ez0_le7} cancel = {total_ez0_pairs_le7} (range [-3, 3])"
        ),
    )

    # 4. Exhaustive two-block cancellation verification (Theorem 1).
    twoblock_checked = 0
    twoblock_nonzero_rhs = 0
    for a_len in (1, 2, 3):
        for alpha in indec_by_len[a_len]:
            for l_len in (2, 3):
                for lam in indec_by_len[l_len]:
                    ez_al = ez_direct(alpha, lam)
                    for b_len in (0, 1, 2):
                        for beta in all_perms_by_len[b_len]:
                            q = direct_sum(lam, beta)
                            p = direct_sum(alpha, q)
                            max_t = min(3, 9 - a_len - l_len)
                            for t_len in range(max_t + 1):
                                for pi in all_perms_by_len[t_len]:
                                    lhs = ez_direct(
                                        p, direct_sum(alpha, direct_sum(lam, pi))
                                    ) - ez_direct(q, direct_sum(lam, pi))
                                    rhs = ez_al * (
                                        ez_direct(q, pi) - ez_direct(p, pi)
                                    )
                                    if lhs != rhs:
                                        raise AssertionError("two-block mismatch")
                                    twoblock_checked += 1
                                    if rhs != 0:
                                        twoblock_nonzero_rhs += 1

    # 5. Targeted high-complexity two-block & polynomial checks spanning EZ in {-3..+3}.
    pos1_alpha, pos1_lam = high_mag_examples[1]
    rep_pairs = [
        ("neg3", (1, 0), (2, 4, 1, 6, 0, 5, 3), -3),
        ("neg2", (2, 1, 0), (5, 2, 1, 4, 3, 0), -2),
        ("neg1", (1, 0), (1, 0), -1),
        ("zero_nontriv", (1, 0), (1, 3, 0, 2), 0),
        ("zero_nontriv2", (1, 0), (2, 0, 3, 1), 0),
        ("zero_nontriv3", (1, 2, 0), (1, 3, 4, 0, 2), 0),
        ("pos1", pos1_alpha, pos1_lam, 1),
        ("pos2", (1, 0), (3, 1, 5, 0, 4, 2), 2),
        ("pos3", (1, 2, 0), (3, 5, 1, 6, 2, 4, 0), 3),
    ]
    poly_checked = 0
    rec_checked = 0
    for tag, alpha, lam, expected_ez in rep_pairs:
        got_ez = ez_direct(alpha, lam)
        em.check(
            f"rep_ez_{tag}",
            got_ez == expected_ez
            and is_indecomposable(alpha)
            and is_indecomposable(lam)
            and len(lam) >= 2,
            f"EZ({perm_str(alpha)}, {perm_str(lam)}) = {got_ez}",
        )
        max_n = 3 if len(lam) >= 5 else 4
        prev_vals: Dict[Tuple[int, int], int] = {}
        for n in range(1, max_n + 1):
            for m in range(1, n + 1):
                lhs = ez_direct(
                    direct_sum(alpha, perm_pow(lam, m)),
                    direct_sum(alpha, perm_pow(lam, n)),
                )
                rhs = poly_formula(got_ez, m, n)
                if lhs != rhs:
                    raise AssertionError(f"poly mismatch on {tag} m={m} n={n}")
                poly_checked += 1
                prev_vals[(m, n)] = lhs
                if n > m:
                    # Verify first-order recurrence P_{m,n}(x) - x P_{m,n-1}(x) = EZ(lam^m, lam^n)
                    if lhs - got_ez * prev_vals[(m, n - 1)] != prop32_formula(m, n):
                        raise AssertionError(f"recurrence mismatch on {tag} m={m} n={n}")
                    rec_checked += 1
        # Two-block identity on pi = lam^2 (host up to length 24 for |EZ|=3)
        q = lam
        p = direct_sum(alpha, lam)
        pi = perm_pow(lam, 2)
        lhs_tb = ez_direct(p, direct_sum(alpha, direct_sum(lam, pi))) - ez_direct(
            q, direct_sum(lam, pi)
        )
        rhs_tb = got_ez * (ez_direct(q, pi) - ez_direct(p, pi))
        if lhs_tb != rhs_tb:
            raise AssertionError(f"high-complexity two-block mismatch on {tag}")
        twoblock_checked += 1
        if rhs_tb != 0:
            twoblock_nonzero_rhs += 1

    # Verify x = +1 alternating-zero family for alpha = 1, lambda = 2413, m = 1, n = 1..4
    x1_vals = [
        ez_direct(direct_sum((0,), p2413), direct_sum((0,), perm_pow(p2413, n)))
        for n in range(1, 5)
    ]
    em.check(
        "x_plus_one_alternating_zeros",
        ez_direct((0,), p2413) == 1 and x1_vals == [-1, 0, -1, 0],
        f"EZ(1, 2413) = +1 gives EZ(1+2413, 1+2413^n) = {x1_vals} for n=1..4",
    )

    # Additional targeted nonzero-RHS two-block checks across all nonzero |lambda| = 4 pairs
    # at (m, n) in {(1, 2), (1, 3), (2, 3)} and all nonzero |lambda| = 5 pairs at (1, 2).
    for lam in indec_by_len[4]:
        for a_len in range(1, 4):
            for alpha in indec_by_len[a_len]:
                ez_al = ez_direct(alpha, lam)
                if ez_al == 0:
                    continue
                for b_pow, t_pow in ((0, 1), (0, 2), (1, 2)):
                    beta = perm_pow(lam, b_pow)
                    pi = perm_pow(lam, t_pow)
                    q = direct_sum(lam, beta)
                    p = direct_sum(alpha, q)
                    lhs_tb = ez_direct(
                        p, direct_sum(alpha, direct_sum(lam, pi))
                    ) - ez_direct(q, direct_sum(lam, pi))
                    rhs_tb = ez_al * (ez_direct(q, pi) - ez_direct(p, pi))
                    if lhs_tb != rhs_tb:
                        raise AssertionError("len4 nonzero two-block mismatch")
                    twoblock_checked += 1
                    if rhs_tb != 0:
                        twoblock_nonzero_rhs += 1
    for lam in indec_by_len[5]:
        for a_len in range(1, 5):
            for alpha in indec_by_len[a_len]:
                ez_al = ez_direct(alpha, lam)
                if ez_al == 0:
                    continue
                q = lam
                p = direct_sum(alpha, q)
                pi = lam
                lhs_tb = ez_direct(
                    p, direct_sum(alpha, direct_sum(lam, pi))
                ) - ez_direct(q, direct_sum(lam, pi))
                rhs_tb = ez_al * (ez_direct(q, pi) - ez_direct(p, pi))
                if lhs_tb != rhs_tb:
                    raise AssertionError("len5 nonzero two-block mismatch")
                twoblock_checked += 1
                if rhs_tb != 0:
                    twoblock_nonzero_rhs += 1

    # Additional exhaustive polynomial checks for |lambda| <= 4, |alpha| <= 3, 1 <= m <= n <= 3.
    for l_len in (2, 3, 4):
        for lam in indec_by_len[l_len]:
            for a_len in range(1, 4):
                for alpha in indec_by_len[a_len]:
                    ez_al = ez_direct(alpha, lam)
                    for n in range(1, 4):
                        for m in range(1, n + 1):
                            lhs = ez_direct(
                                direct_sum(alpha, perm_pow(lam, m)),
                                direct_sum(alpha, perm_pow(lam, n)),
                            )
                            if lhs != poly_formula(ez_al, m, n):
                                raise AssertionError("exhaustive poly mismatch")
                            poly_checked += 1

    em.check(
        "twoblock_and_poly_all_pass",
        twoblock_checked > 0 and poly_checked > 0 and rec_checked > 0,
        (
            f"{twoblock_checked} two-block ({twoblock_nonzero_rhs} nonzero RHS), "
            f"{poly_checked} polynomial, and {rec_checked} first-order recurrence checks"
        ),
    )

    # 6. Direct Conjecture 35 verification (nontrivial |lambda|=4 pairs + |lambda|=1 + m > n)
    #    plus empirical suffix diagnostic on all nontrivial |lambda|=4 pairs.
    conj35_checked = 0
    suffix_diag_checked = 0
    len4_nontriv = [
        (a, l)
        for a in indec_by_len[1] + indec_by_len[2] + indec_by_len[3]
        for l in indec_by_len[4]
        if ez_has_cover(a, l) and ez_direct(a, l) == 0
    ]
    for alpha, lam in len4_nontriv:
        for n in range(1, 4):
            for m in range(1, 4):
                v1 = ez_direct(
                    direct_sum(alpha, perm_pow(lam, m)),
                    direct_sum(alpha, perm_pow(lam, n)),
                )
                v2 = ez_direct(perm_pow(lam, m), perm_pow(lam, n))
                if v1 != v2:
                    raise AssertionError("conj35 mismatch len4")
                if m <= n and v2 != prop32_formula(m, n):
                    raise AssertionError("prop32 mismatch len4")
                if m > n and v2 != 0:
                    raise AssertionError("m > n nonzero")
                conj35_checked += 1
                vsuf = ez_direct(
                    direct_sum(perm_pow(lam, m), alpha),
                    direct_sum(perm_pow(lam, n), alpha),
                )
                if vsuf != v2:
                    raise AssertionError("suffix diagnostic mismatch")
                suffix_diag_checked += 1
    lam1 = (0,)
    for a_len in (2, 3, 4):
        for alpha in indec_by_len[a_len]:
            if ez_direct(alpha, lam1) != 0:
                raise AssertionError("expected EZ(alpha, 1) = 0")
            for n in range(1, 5):
                for m in range(1, 5):
                    v1 = ez_direct(
                        direct_sum(alpha, perm_pow(lam1, m)),
                        direct_sum(alpha, perm_pow(lam1, n)),
                    )
                    v2 = ez_direct(perm_pow(lam1, m), perm_pow(lam1, n))
                    if v1 != v2:
                        raise AssertionError("conj35 mismatch len1")
                    conj35_checked += 1
    em.check(
        "conjecture_35_all_pass",
        conj35_checked > 0 and suffix_diag_checked > 0,
        (
            f"{conj35_checked} Conjecture 35 checks including |lambda|=1 and m > n; "
            f"{suffix_diag_checked} suffix empirical checks matched"
        ),
    )

    # 7. Explicit sharpness counterexamples.
    def eval_twoblock(a: Perm, l: Perm, b: Perm, pi: Perm) -> Tuple[int, int]:
        q = direct_sum(l, b)
        p = direct_sum(a, q)
        lhs = ez_direct(p, direct_sum(a, direct_sum(l, pi))) - ez_direct(
            q, direct_sum(l, pi)
        )
        rhs = ez_direct(a, l) * (ez_direct(q, pi) - ez_direct(p, pi))
        return lhs, rhs

    ce1_lhs, ce1_rhs = eval_twoblock((0,), (0,), (), (0,))
    ce2_lhs, ce2_rhs = eval_twoblock((0, 1), p2413, (), p2413)
    ce3_lhs, ce3_rhs = eval_twoblock(p21, (1, 0, 3, 2), (), (1, 0, 3, 2))
    ce4_lhs = ez_direct(
        direct_sum(p21, perm_pow(p21, 1)), direct_sum(p21, perm_pow(p21, 2))
    )
    ce4_rhs = ez_direct(perm_pow(p21, 1), perm_pow(p21, 2))
    ce5_lhs = ez_direct(
        direct_sum(p21, perm_pow(p2413, 1)), direct_sum(p21, perm_pow(p2413, 0))
    )
    ce5_rhs = ez_direct(perm_pow(p2413, 1), perm_pow(p2413, 0))

    em.check(
        "sharpness_counterexamples",
        (ce1_lhs, ce1_rhs) == (0, 1)
        and (ce2_lhs, ce2_rhs) == (-1, 0)
        and (ce3_lhs, ce3_rhs) == (-3, -1)
        and (ce4_lhs, ce4_rhs) == (2, 1)
        and (ce5_lhs, ce5_rhs) == (0, 1),
        "All 5 hypothesis-sharpness counterexamples verified",
    )

    # High-complexity |EZ|=2 and |EZ|=3 showcase values at (m=1, n=3)
    hc_pos2_lhs, hc_pos2_rhs = eval_twoblock(
        (1, 0), (3, 1, 5, 0, 4, 2), (), perm_pow((3, 1, 5, 0, 4, 2), 2)
    )
    hc_neg2_lhs, hc_neg2_rhs = eval_twoblock(
        (2, 1, 0), (5, 2, 1, 4, 3, 0), (), perm_pow((5, 2, 1, 4, 3, 0), 2)
    )
    hc_neg3_lhs, hc_neg3_rhs = eval_twoblock(
        (1, 0), (2, 4, 1, 6, 0, 5, 3), (), perm_pow((2, 4, 1, 6, 0, 5, 3), 2)
    )
    hc_pos3_lhs, hc_pos3_rhs = eval_twoblock(
        (1, 2, 0), (3, 5, 1, 6, 2, 4, 0), (), perm_pow((3, 5, 1, 6, 2, 4, 0), 2)
    )
    em.check(
        "high_complexity_ez2_ez3",
        hc_pos2_lhs == hc_pos2_rhs == -2
        and hc_neg2_lhs == hc_neg2_rhs == -6
        and hc_neg3_lhs == hc_neg3_rhs == -12
        and hc_pos3_lhs == hc_pos3_rhs == -6,
        "Simultaneously nonzero |EZ|=2,3 checks at host lengths 20, 21, 23, and 24",
    )

    # Unrestricted multi-block counterexample with nonzero cross-block EZ(A, B) = -1:
    # A = 21, B = 24153 => EZ(A + B, A^2 + B^2) = -2 != -1.
    mb_a = (1, 0)
    mb_b = (1, 3, 0, 4, 2)
    mb_cross_ez = ez_direct(mb_a, mb_b)
    mb_actual_ez = ez_direct(
        direct_sum(mb_a, mb_b), direct_sum(perm_pow(mb_a, 2), perm_pow(mb_b, 2))
    )
    em.check(
        "unrestricted_multiblock_counterexample",
        is_indecomposable(mb_a)
        and is_indecomposable(mb_b)
        and mb_cross_ez == -1
        and mb_actual_ez == -2,
        "A=21, B=24153: EZ(A,B) = -1, EZ(A+B, A^2+B^2) = -2 != -1",
    )

    # Emit primary scalars cited in prose
    em.emit("dual_exhaustive_pairs", dual_exhaustive_pairs)
    em.emit("twoblock_checked", twoblock_checked)
    em.emit("twoblock_nonzero_rhs", twoblock_nonzero_rhs)
    em.emit("poly_checked", poly_checked)
    em.emit("rec_checked", rec_checked)
    em.emit("conj35_checked", conj35_checked)
    em.emit("suffix_diag_checked", suffix_diag_checked)
    em.emit("total_indec_pairs_le7", total_indec_pairs_le7)
    em.emit("total_ez0_pairs_le7", total_ez0_pairs_le7)
    em.emit("total_single_block_ez0_le7", total_single_block_ez0_le7)
    em.emit("total_single_def26_le7", total_single_def26_le7)
    em.emit("total_sb_not_single_le7", total_sb_not_single_le7)
    em.emit("total_nontrivial_ez0_le7", total_nontrivial_ez0_le7)
    em.emit("total_beyond_prop33_ez0_le7", total_beyond_prop33_ez0_le7)
    em.emit("total_nonzero_le7", total_nonzero_le7)
    em.emit("total_neg_le7", total_neg_le7)
    em.emit("total_pos_le7", total_pos_le7)
    em.emit("total_neg_le6", total_neg_le6)
    em.emit("total_pos_le6", total_pos_le6)
    em.emit("total_indec_pairs_le6", total_indec_pairs_le6, auxiliary=True)
    em.emit("total_ez0_pairs_le6", total_ez0_pairs_le6, auxiliary=True)
    em.emit("total_beyond_prop33_ez0_le6", total_beyond_prop33_ez0_le6, auxiliary=True)

    nontriv_share = round(100.0 * total_nontrivial_ez0_le7 / total_ez0_pairs_le7, 1)
    em.emit("nontriv_share_pct", nontriv_share, tex=f"{nontriv_share:.1f}")
    beyond_prop33_share = round(
        100.0 * total_beyond_prop33_ez0_le7 / total_ez0_pairs_le7, 1
    )
    em.emit(
        "beyond_prop33_share_pct",
        beyond_prop33_share,
        tex=f"{beyond_prop33_share:.1f}",
    )
    # Outward tenth-percent enclosure across 4 <= |lambda| <= 7 verified by integer cross-multiplication
    beyond_fracs = [
        (census_by_len[k]["ez0_beyond_prop33"], census_by_len[k]["ez0_total"])
        for k in range(4, 8)
    ]
    min_tenths = min((1000 * u) // v for u, v in beyond_fracs)
    max_tenths = max((1000 * u + v - 1) // v for u, v in beyond_fracs)
    em.check(
        "beyond_share_outward_enclosure",
        all(min_tenths * v <= 1000 * u <= max_tenths * v for u, v in beyond_fracs)
        and min_tenths == 189
        and max_tenths == 230,
        (
            f"Outward tenth-percent enclosure verified across |lambda|=4..7: "
            f"{min_tenths / 10:.1f}% <= share <= {max_tenths / 10:.1f}%"
        ),
    )
    em.emit(
        "min_beyond_share_floor_pct",
        min_tenths / 10.0,
        tex=f"{min_tenths / 10:.1f}",
    )
    em.emit(
        "max_beyond_share_ceil_pct",
        max_tenths / 10.0,
        tex=f"{max_tenths / 10:.1f}",
    )
    em.emit("ex9_supports", len(ex9_supports))
    em.emit("ex9_ez", ex9_ez)
    em.emit("w21_2413_supports", len(w_supports))
    em.emit("len4_nontriv_count", len(len4_nontriv))
    em.emit("hc_pos2_lhs", hc_pos2_lhs, auxiliary=True)
    em.emit("hc_neg2_lhs", hc_neg2_lhs, auxiliary=True)
    em.emit("hc_neg3_lhs", hc_neg3_lhs)
    em.emit("hc_pos3_lhs", hc_pos3_lhs)
    em.emit("mb_actual_ez", mb_actual_ez)
    em.emit("mb_cross_ez", mb_cross_ez, auxiliary=True)
    em.emit("pos1_alpha", perm_str(pos1_alpha), auxiliary=True)
    em.emit("pos1_lam", perm_str(pos1_lam), auxiliary=True)

    # Auxiliary & per-length values used in prose and figures
    for k in range(1, 8):
        em.emit(f"indec_count_{k}", len(indec_by_len[k]), auxiliary=True)
    for l_len in range(2, 8):
        r = census_by_len[l_len]
        em.emit(f"len{l_len}_pairs", r["pairs_alpha_lt_lam"], auxiliary=True)
        em.emit(f"len{l_len}_ez0", r["ez0_total"], auxiliary=True)
        em.emit(f"len{l_len}_single", r["ez0_single_block"], auxiliary=True)
        em.emit(f"len{l_len}_single_def26", r["ez0_single_def26"], auxiliary=True)
        em.emit(f"len{l_len}_sb_not_single", r["ez0_sb_not_single"], auxiliary=True)
        em.emit(f"len{l_len}_nontriv", r["ez0_nontrivial"], auxiliary=True)
        em.emit(f"len{l_len}_beyond_prop33", r["ez0_beyond_prop33"], auxiliary=True)
        em.emit(f"len{l_len}_nonzero", r["ez_nonzero"], auxiliary=True)
    for v_key, v_name in [
        (-3, "neg3"),
        (-2, "neg2"),
        (-1, "neg1"),
        (0, "zero"),
        (1, "pos1"),
        (2, "pos2"),
        (3, "pos3"),
    ]:
        em.emit(f"hist_{v_name}", ez_value_hist.get(v_key, 0), auxiliary=True)
    hist_other = sum(
        v for k, v in ez_value_hist.items() if k not in (-3, -2, -1, 0, 1, 2, 3)
    )
    em.emit("hist_other", hist_other, auxiliary=True)
    em.emit("ce1_lhs", ce1_lhs, auxiliary=True)
    em.emit("ce1_rhs", ce1_rhs, auxiliary=True)
    em.emit("ce2_lhs", ce2_lhs, auxiliary=True)
    em.emit("ce2_rhs", ce2_rhs, auxiliary=True)
    em.emit("ce3_lhs", ce3_lhs, auxiliary=True)
    em.emit("ce3_rhs", ce3_rhs, auxiliary=True)
    em.emit("ce4_lhs", ce4_lhs, auxiliary=True)
    em.emit("ce4_rhs", ce4_rhs, auxiliary=True)
    em.emit("ce5_lhs", ce5_lhs, auxiliary=True)
    em.emit("ce5_rhs", ce5_rhs, auxiliary=True)

    # Emit verified polynomial evaluation values for Figure 1 right panel (x in -3..3)
    for x_val, x_name in [
        (-3, "m3"),
        (-2, "m2"),
        (-1, "m1"),
        (0, "z0"),
        (1, "p1"),
        (2, "p2"),
        (3, "p3"),
    ]:
        em.emit(f"poly_1_4_{x_name}", poly_formula(x_val, 1, 4), auxiliary=True)
        em.emit(f"poly_2_5_{x_name}", poly_formula(x_val, 2, 5), auxiliary=True)
        em.emit(f"poly_1_3_{x_name}", poly_formula(x_val, 1, 3), auxiliary=True)

    # Emit LaTeX table rows for Table 2 (Sharpness Counterexamples)
    sharp_rows = "\n".join(
        [
            rf"Thm.~\ref{{thm:two-block}} & $|\lambda| \ge 2$ & $(1, 1, \emptyset, 1)$ & ${ce1_lhs}$ & ${ce1_rhs}$ \\",
            rf"Thm.~\ref{{thm:two-block}} & $\alpha$ indecomp. & $(12, 2413, \emptyset, 2413)$ & ${ce2_lhs}$ & ${ce2_rhs}$ \\",
            rf"Thm.~\ref{{thm:two-block}} & $\lambda$ indecomp. & $(21, 2143, \emptyset, 2143)$ & ${ce3_lhs}$ & ${ce3_rhs}$ \\",
            rf"Thm.~\ref{{thm:conjecture-35}} & $\mathrm{{EZ}}(\alpha,\lambda)=0$ & $(21, 21;\, m{{=}}1, n{{=}}2)$ & ${ce4_lhs}$ & ${ce4_rhs}$ \\",
            rf"Thm.~\ref{{thm:conjecture-35}} & $n \ge 1$ & $(21, 2413;\, m{{=}}1, n{{=}}0)$ & ${ce5_lhs}$ & ${ce5_rhs}$ \\",
        ]
    )
    em.emit_table("tbl_sharpness_rows", sharp_rows)

    # Emit LaTeX table rows for Table 3 (Exhaustive Census for |lambda| <= 7)
    census_lines: List[str] = []
    for l_len in range(2, 8):
        r = census_by_len[l_len]
        census_lines.append(
            rf"${l_len}$ & ${r['indec_count']:,}$ & ${r['pairs_alpha_lt_lam']:,}$ & "
            rf"${r['ez0_single_def26']:,}$ & ${r['ez0_sb_not_single']:,}$ & "
            rf"${r['ez0_nontrivial']:,}$ & ${r['ez_nonzero']:,}$ \\"
        )
    census_lines.append(r"\midrule")
    census_lines.append(
        rf"Total & ${sum(census_by_len[k]['indec_count'] for k in range(2, 8)):,}$ & "
        rf"${total_indec_pairs_le7:,}$ & ${total_single_def26_le7:,}$ & "
        rf"${total_sb_not_single_le7:,}$ & ${total_nontrivial_ez0_le7:,}$ & "
        rf"${total_nonzero_le7:,}$ \\"
    )
    em.emit_table("tbl_census_rows", "\n".join(census_lines))

    em.save()


if __name__ == "__main__":
    main()
