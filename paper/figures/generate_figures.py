#!/usr/bin/env python3
"""Deterministic matplotlib figure generator for Smith's Conjecture 35 preprint.

Reads ONLY numbers.json (produced hermetically by compute.py) and writes:
  1. figures/hero_two_block_cancellation.png  (3.5:1 hero banner, 2 panels)
  2. figures/fig_case_decomposition.png       (Two-block dual factorization diagram)
  3. figures/fig_ez_census_polynomial.png     (Census of EZ=0 regimes & value distribution, |lambda| <= 7)
"""

from __future__ import annotations

# Standard Library
import json
import math
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np


NAVY = "#1B365D"
SLATE = "#4A607A"
TEAL = "#1F7A8C"
AMBER = "#D97706"
CRIMSON = "#B91C1C"
LIGHT_BG = "#F8FAFC"
GRID = "#E2E8F0"
GOLD_BG = "#FEF3C7"
TEAL_BG = "#E0F2FE"
RED_BG = "#FEE2E2"
INK = "#0F172A"
MUTED = "#64748B"


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 8.5,
            "axes.titlesize": 9.5,
            "axes.titleweight": "bold",
            "axes.labelsize": 8.5,
            "xtick.labelsize": 8.0,
            "ytick.labelsize": 8.0,
            "axes.edgecolor": SLATE,
            "axes.linewidth": 0.8,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.dpi": 300,
        }
    )


def val_int(values: dict, key: str) -> int:
    return int(values[key]["raw"])


def poly_val(x: np.ndarray, m: int, n: int) -> np.ndarray:
    res = np.zeros_like(x, dtype=float)
    for k in range(n - m + 1):
        sign = -1.0 if ((n - m + 1 - k) & 1) else 1.0
        res += sign * math.comb(n - 1 - k, m - 1) * (x ** k)
    return res


def make_hero(values: dict, out_path: Path) -> None:
    """Wide 3.5:1 hero figure (11.2 x 3.2 in) with two balanced panels."""
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.2, 3.2), gridspec_kw={"width_ratios": [1.18, 1.0]}
    )
    fig.subplots_adjust(left=0.055, right=0.98, top=0.84, bottom=0.17, wspace=0.25)

    # --- Left panel: Block-isolated permutation plot of 21 (+) 2413 (+) 2413 ---
    perm = [2, 1, 4, 6, 3, 5, 8, 10, 7, 9]
    xs = np.arange(1, 11)

    blocks = [
        (0.55, 2.45, 0.55, 2.45, "#E8EEF6", NAVY, r"$A = \alpha = 21$"),
        (2.55, 6.45, 2.55, 6.45, "#E0F2FE", TEAL, r"$L = \lambda = 2413$"),
        (6.55, 10.45, 6.55, 10.45, "#F1F5F9", SLATE, r"$T = \pi = 2413$"),
    ]
    for x0, x1, y0, y1, bg, ec, _ in blocks:
        rect = mpatches.FancyBboxPatch(
            (x0, y0),
            x1 - x0,
            y1 - y0,
            boxstyle="round,pad=0.02,rounding_size=0.14",
            facecolor=bg,
            edgecolor=ec,
            linewidth=1.1,
            zorder=1,
        )
        ax1.add_patch(rect)

    for cut in (2.5, 6.5):
        ax1.axvline(cut, color=CRIMSON, linestyle="--", linewidth=1.0, alpha=0.8, zorder=2)
        ax1.axhline(cut, color=CRIMSON, linestyle=":", linewidth=0.75, alpha=0.45, zorder=2)

    arcs = [
        (3, 4, 5, 3, AMBER, "-"),
        (4, 6, 5, 3, SLATE, "--"),
        (4, 6, 6, 5, TEAL, "-"),
    ]
    for xa, ya, xb, yb, col, ls in arcs:
        ax1.plot([xa, xb], [ya, yb], color=col, linestyle=ls, linewidth=1.7, alpha=0.88, zorder=3)

    ax1.plot([1, 2], [2, 1], color=NAVY, linewidth=2.2, alpha=0.65, zorder=3)

    colors = [NAVY] * 2 + [TEAL] * 4 + [SLATE] * 4
    ax1.scatter(xs, perm, s=46, c=colors, edgecolors="white", linewidth=0.8, zorder=5)

    ax1.text(1.5, 3.05, r"$A=\alpha=21$", ha="center", va="bottom", fontsize=8.0, color=NAVY, fontweight="bold")
    ax1.text(4.5, 7.0, r"$L=\lambda=2413$", ha="center", va="bottom", fontsize=8.0, color=TEAL, fontweight="bold")
    ax1.text(8.5, 5.75, r"$T=\pi=2413$", ha="center", va="top", fontsize=8.0, color=SLATE, fontweight="bold")

    ax1.annotate(
        "3 rightmost supports in $L$:\n"
        r"$\{S_1,S_3\}$ ($+$), $\{S_1,S_2,S_3\}$ ($-$)" "\n"
        r"$\Rightarrow\ \mathrm{EZ}(21,2413)=+1-1=0$",
        xy=(5.25, 3.05),
        xytext=(6.78, 0.72),
        fontsize=6.8,
        color=INK,
        ha="left",
        va="bottom",
        bbox=dict(boxstyle="round,pad=0.26", facecolor="white", edgecolor=TEAL, linewidth=0.85, alpha=0.97),
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95, connectionstyle="arc3,rad=-0.12"),
        zorder=6,
    )
    ax1.annotate(
        "no crossing\nadjacency",
        xy=(2.5, 9.25),
        xytext=(1.42, 9.45),
        ha="center",
        va="center",
        fontsize=6.9,
        color=CRIMSON,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="white", edgecolor=CRIMSON, linewidth=0.65, alpha=0.95),
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.85),
        zorder=6,
    )

    ax1.set_xlim(0.3, 10.7)
    ax1.set_ylim(0.3, 10.75)
    ax1.set_xticks(range(1, 11))
    ax1.set_yticks([2, 4, 6, 8, 10])
    ax1.set_xlabel("Position in $\\alpha \\oplus \\lambda \\oplus \\pi$")
    ax1.set_ylabel("Value")
    ax1.set_title("(a) Adjacency-isolated blocks & signed cancellation in $L$")
    ax1.grid(color=GRID, linewidth=0.45, alpha=0.6)

    # --- Right panel: Exact polynomial law P_{m,n}(x) over realized x in {-3..+3} ---
    x_grid = np.linspace(-3.18, 3.18, 350)
    y_14 = poly_val(x_grid, 1, 4)
    y_25 = poly_val(x_grid, 2, 5)
    x_pts_nz = np.array([-3, -2, -1, 1, 2, 3])
    y14_pts_nz = np.array(
        [
            val_int(values, "poly_1_4_m3"),
            val_int(values, "poly_1_4_m2"),
            val_int(values, "poly_1_4_m1"),
            val_int(values, "poly_1_4_p1"),
            val_int(values, "poly_1_4_p2"),
            val_int(values, "poly_1_4_p3"),
        ]
    )
    y25_pts_nz = np.array(
        [
            val_int(values, "poly_2_5_m3"),
            val_int(values, "poly_2_5_m2"),
            val_int(values, "poly_2_5_m1"),
            val_int(values, "poly_2_5_p1"),
            val_int(values, "poly_2_5_p2"),
            val_int(values, "poly_2_5_p3"),
        ]
    )

    ax2.axhline(0, color=GRID, linewidth=0.95, zorder=1)
    ax2.axvline(0, color=AMBER, linestyle="--", linewidth=1.2, alpha=0.9, zorder=2)

    ax2.plot(x_grid, y_25, color=NAVY, linewidth=2.0, label=r"$(m,n)=(2,5)$: $4-3x+2x^2-x^3$", zorder=3)
    ax2.plot(x_grid, y_14, color=TEAL, linewidth=1.9, linestyle="-.", label=r"$(m,n)=(1,4)$: $1-x+x^2-x^3$", zorder=3)

    ax2.scatter(x_pts_nz, y25_pts_nz, color=NAVY, s=26, zorder=5, edgecolors="white", linewidth=0.6)
    ax2.scatter(x_pts_nz, y14_pts_nz, color=TEAL, s=26, marker="s", zorder=5, edgecolors="white", linewidth=0.6)

    # Distinct, geometrically non-touching x=0 markers (center gap 5.03 pt > max span 4.16 pt)
    ax2.scatter(
        [0],
        [val_int(values, "poly_2_5_z0")],
        color=AMBER,
        s=12,
        marker="o",
        edgecolors=INK,
        linewidth=0.7,
        zorder=6,
    )
    ax2.scatter(
        [0],
        [val_int(values, "poly_1_4_z0")],
        color=AMBER,
        s=12,
        marker="s",
        edgecolors=INK,
        linewidth=0.7,
        zorder=6,
    )
    ax2.annotate(
        "Conjecture 35 ($x=0$):\ncollapses to Prop. 32",
        xy=(0.04, 4.4),
        xytext=(0.76, 23.0),
        fontsize=7.0,
        color=INK,
        bbox=dict(boxstyle="round,pad=0.25", facecolor=GOLD_BG, edgecolor=AMBER, linewidth=0.8),
        arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.05, connectionstyle="arc3,rad=-0.16"),
    )
    ax2.annotate(
        r"$x=-1$ ($\alpha=\lambda$):" "\n" r"$\mathrm{EZ}(\lambda^{m+1},\lambda^{n+1})$",
        xy=(-1.0, 10.0),
        xytext=(-1.35, 44.5),
        fontsize=6.9,
        color=NAVY,
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#EFF6FF", edgecolor=NAVY, linewidth=0.75),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95, connectionstyle="arc3,rad=0.14"),
        zorder=6,
    )
    ax2.annotate(
        r"$x=+1$: $P_{1,4}(1)=0$",
        xy=(1.0, 0.0),
        xytext=(1.04, -19.5),
        fontsize=6.8,
        color=TEAL,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F0FDFA", edgecolor=TEAL, linewidth=0.75),
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9, connectionstyle="arc3,rad=-0.14"),
        zorder=6,
    )

    ax2.set_xlim(-3.35, 3.35)
    ax2.set_ylim(-26.0, 66.0)
    ax2.set_xticks([-3, -2, -1, 0, 1, 2, 3])
    ax2.set_xlabel(r"$x = \mathrm{EZ}(\alpha,\lambda)$ (realized integer points marked)")
    ax2.set_ylabel(r"$\mathrm{EZ}(\alpha\oplus\lambda^m,\ \alpha\oplus\lambda^n)$")
    ax2.set_title(r"(b) Exact polynomial deformation in $x = \mathrm{EZ}(\alpha,\lambda)$")
    ax2.legend(loc="lower left", fontsize=6.7, frameon=True, framealpha=0.95, edgecolor=GRID)
    ax2.grid(color=GRID, linewidth=0.45, alpha=0.6)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_case_decomposition(out_path: Path) -> None:
    """Visual schematic of the three tail-subset regimes in Theorem 1."""
    fig, ax = plt.subplots(figsize=(7.6, 2.75))
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 5.2)
    ax.axis("off")

    ax.text(
        5.0,
        4.95,
        r"Tail-Conditioned Dual Factorization for $\mathrm{EZ}(p, A\oplus L\oplus T) - \mathrm{EZ}(q, L\oplus T)$",
        ha="center",
        va="center",
        fontsize=9.6,
        fontweight="bold",
        color=NAVY,
    )
    ax.text(
        5.0,
        4.55,
        r"Fix tail subset $U \subseteq T$ (weight $(-1)^{|T|-|U|}$); sum avoiding prefix pairs $(U_A, U_L)$ vs. $U_L$",
        ha="center",
        va="center",
        fontsize=7.9,
        color=MUTED,
    )

    cols = [
        {
            "x": 0.2,
            "w": 3.05,
            "title": "Regime 1: $U$ avoids $q$",
            "sub": "(hence $U$ also avoids $p$)",
            "bg": "#F8FAFC",
            "ec": SLATE,
            "hc": SLATE,
            "short": "Shorter $L\\oplus T$:\nonly $U_L=L$ blocked\nif $U$ supports $\\beta$\nSum: $-\\mathbf{1}[U\\ \\mathrm{supp}\\ \\beta]$",
            "large": "Larger $A\\oplus L\\oplus T$:\nonly $(A,L)$ blocked\nif $U$ supports $\\beta$\nSum: $-\\mathbf{1}[U\\ \\mathrm{supp}\\ \\beta]$",
            "diff": "Difference $= 0$",
            "diff_bg": "#E2E8F0",
            "diff_fg": INK,
        },
        {
            "x": 3.475,
            "w": 3.05,
            "title": "Regime 2: $U$ supports $p$",
            "sub": "(hence $U$ also supports $q$)",
            "bg": "#F8FAFC",
            "ec": SLATE,
            "hc": SLATE,
            "short": "Shorter $L\\oplus T$:\n$U$ already contains $q$\nNo $U_L$ avoids $q$\nSum: $0$",
            "large": "Larger $A\\oplus L\\oplus T$:\n$U$ already contains $p$\nNo $(U_A,U_L)$ avoids $p$\nSum: $0$",
            "diff": "Difference $= 0$",
            "diff_bg": "#E2E8F0",
            "diff_fg": INK,
        },
        {
            "x": 6.75,
            "w": 3.05,
            "title": "Regime 3: $U$ supp. $q$, avoids $p$",
            "sub": "(exact surviving tail zone)",
            "bg": "#FEFCE8",
            "ec": AMBER,
            "hc": "#92400E",
            "short": "Shorter $L\\oplus T$:\n$U$ already contains $q$\nNo $U_L$ avoids $q$\nSum: $0$",
            "large": "Larger $A\\oplus L\\oplus T$:\n$U_A \\subset A$ proper (wt $-1$)\nand $U_L$ avoids $\\alpha$ in $L$\nSum: $-\\mathrm{EZ}(\\alpha,\\lambda)$",
            "diff": r"Difference $= -\mathrm{EZ}(\alpha,\lambda)$",
            "diff_bg": GOLD_BG,
            "diff_fg": "#78350F",
        },
    ]

    for c in cols:
        x, w = c["x"], c["w"]
        outer = mpatches.FancyBboxPatch(
            (x, 0.95),
            w,
            3.28,
            boxstyle="round,pad=0.02,rounding_size=0.14",
            facecolor=c["bg"],
            edgecolor=c["ec"],
            linewidth=1.25,
        )
        ax.add_patch(outer)
        ax.text(x + w / 2, 3.98, c["title"], ha="center", va="center", fontsize=8.1, fontweight="bold", color=c["hc"])
        ax.text(x + w / 2, 3.68, c["sub"], ha="center", va="center", fontsize=7.0, color=MUTED)

        b1 = mpatches.FancyBboxPatch(
            (x + 0.14, 2.52),
            w - 0.28,
            0.96,
            boxstyle="round,pad=0.02,rounding_size=0.09",
            facecolor="white",
            edgecolor=GRID,
            linewidth=0.9,
        )
        b2 = mpatches.FancyBboxPatch(
            (x + 0.14, 1.44),
            w - 0.28,
            0.96,
            boxstyle="round,pad=0.02,rounding_size=0.09",
            facecolor="white",
            edgecolor=GRID,
            linewidth=0.9,
        )
        ax.add_patch(b1)
        ax.add_patch(b2)
        ax.text(x + w / 2, 3.00, c["short"], ha="center", va="center", fontsize=7.0, color=INK, linespacing=1.25)
        ax.text(x + w / 2, 1.92, c["large"], ha="center", va="center", fontsize=7.0, color=INK, linespacing=1.25)

        pill = mpatches.FancyBboxPatch(
            (x + 0.22, 1.03),
            w - 0.44,
            0.31,
            boxstyle="round,pad=0.02,rounding_size=0.08",
            facecolor=c["diff_bg"],
            edgecolor=c["ec"],
            linewidth=0.9,
        )
        ax.add_patch(pill)
        ax.text(x + w / 2, 1.185, c["diff"], ha="center", va="center", fontsize=7.6, fontweight="bold", color=c["diff_fg"])

    synth = mpatches.FancyBboxPatch(
        (0.2, 0.08),
        9.6,
        0.68,
        boxstyle="round,pad=0.02,rounding_size=0.12",
        facecolor="#EFF6FF",
        edgecolor=NAVY,
        linewidth=1.1,
    )
    ax.add_patch(synth)
    ax.text(
        5.0,
        0.42,
        r"Sum over $U \subseteq T$ with tail weight $(-1)^{|T|-|U|}$:" "\n"
        r"$\mathrm{EZ}(p, A\oplus L\oplus T) - \mathrm{EZ}(q, L\oplus T) "
        r"= -\mathrm{EZ}(\alpha,\lambda)[\mathrm{EZ}(p,\pi) - \mathrm{EZ}(q,\pi)] "
        r"= \mathrm{EZ}(\alpha,\lambda)[\mathrm{EZ}(q,\pi) - \mathrm{EZ}(p,\pi)]$",
        ha="center",
        va="center",
        fontsize=7.3,
        color=NAVY,
        fontweight="bold",
        linespacing=1.35,
    )

    fig.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.02)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_census(values: dict, out_path: Path) -> None:
    """Two-panel empirical census over all indecomposable pairs alpha < lambda, |lambda| <= 7."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 2.65))
    fig.subplots_adjust(left=0.085, right=0.975, top=0.83, bottom=0.19, wspace=0.28)

    # Panel (a): Share (%) of EZ(alpha, lambda)=0 pairs by Def. 26 regime for |lambda| = 2..7
    lens = [2, 3, 4, 5, 6, 7]
    singles = [val_int(values, f"len{k}_single_def26") for k in lens]
    sb_not_s = [val_int(values, f"len{k}_sb_not_single") for k in lens]
    nontriv = [val_int(values, f"len{k}_nontriv") for k in lens]
    totals = [s + sb + nt for s, sb, nt in zip(singles, sb_not_s, nontriv)]
    beyond = [sb + nt for sb, nt in zip(sb_not_s, nontriv)]

    p_single = [100.0 * s / t for s, t in zip(singles, totals)]
    p_sb = [100.0 * sb / t for sb, t in zip(sb_not_s, totals)]
    p_nt = [100.0 * nt / t for nt, t in zip(nontriv, totals)]
    p_bot_nt = [a + b for a, b in zip(p_single, p_sb)]

    x = np.arange(len(lens))
    w = 0.58

    ax1.bar(x, p_single, width=w, color=SLATE, alpha=0.84, label="Single (Def. 26, Prop. 33)")
    ax1.bar(
        x,
        p_sb,
        width=w,
        bottom=p_single,
        color=TEAL,
        edgecolor=INK,
        linewidth=0.5,
        label="Single-block, not single",
    )
    ax1.bar(
        x,
        p_nt,
        width=w,
        bottom=p_bot_nt,
        color=AMBER,
        edgecolor=INK,
        linewidth=0.55,
        label=r"Signed cancel. ($\mathrm{EZ}^{\alpha,\lambda}\neq\emptyset$)",
    )

    for i, (tot, bnd) in enumerate(zip(totals, beyond)):
        pct = 100.0 * bnd / tot
        lbl = f"{tot:,}\n({pct:.1f}%)" if bnd > 0 else f"{tot}\n(0%)"
        ax1.text(i, 102.0, lbl, ha="center", va="bottom", fontsize=6.0, color=INK)

    ax1.set_xticks(x)
    ax1.set_xticklabels([f"$|\\lambda|={k}$" for k in lens], fontsize=7.4)
    ax1.set_ylabel(r"Share of $\mathrm{EZ}(\alpha,\lambda)=0$ pairs (%)")
    ax1.set_ylim(0, 126)
    ax1.set_yticks([0, 20, 40, 60, 80, 100])
    ax1.set_title(r"(a) Def. 26 split of $\mathrm{EZ}=0$ pairs ($|\lambda|\leq 7$)")
    ax1.legend(loc="lower left", fontsize=6.1, frameon=True, framealpha=0.95, edgecolor=GRID)
    ax1.grid(axis="y", color=GRID, linewidth=0.5)

    # Panel (b): Distribution of realized EZ(alpha, lambda) across all |lambda| <= 7 pairs
    ez_vals = [-3, -2, -1, 0, 1, 2, 3]
    counts = [
        val_int(values, "hist_neg3"),
        val_int(values, "hist_neg2"),
        val_int(values, "hist_neg1"),
        val_int(values, "hist_zero"),
        val_int(values, "hist_pos1"),
        val_int(values, "hist_pos2"),
        val_int(values, "hist_pos3"),
    ]
    bar_colors = [NAVY, CRIMSON, TEAL, AMBER, TEAL, CRIMSON, NAVY]
    ax2.bar(ez_vals, counts, width=0.64, color=bar_colors, edgecolor=INK, linewidth=0.55, alpha=0.88)
    ax2.set_yscale("log")
    for xv, cnt in zip(ez_vals, counts):
        ax2.text(xv, cnt * 1.24, f"{cnt:,}", ha="center", va="bottom", fontsize=6.6, color=INK, fontweight="bold")

    ax2.set_xticks(ez_vals)
    ax2.set_xlabel(r"Exact value of $\mathrm{EZ}(\alpha,\lambda)$")
    ax2.set_ylabel("Pair count (log scale)")
    ax2.set_ylim(1, max(counts) * 5.2)
    ax2.set_title(r"(b) Realized $\mathrm{EZ}(\alpha,\lambda)$ for $|\lambda|\leq 7$")
    ax2.grid(axis="y", color=GRID, linewidth=0.5)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def main() -> None:
    setup_style()
    fig_dir = Path(__file__).resolve().parent
    paper_dir = fig_dir.parent
    numbers = json.loads((paper_dir / "numbers.json").read_text(encoding="utf-8"))
    values = numbers["values"]
    make_hero(values, fig_dir / "hero_two_block_cancellation.png")
    make_case_decomposition(fig_dir / "fig_case_decomposition.png")
    make_census(values, fig_dir / "fig_ez_census_polynomial.png")
    print("Generated 3 figures cleanly.")


if __name__ == "__main__":
    main()
