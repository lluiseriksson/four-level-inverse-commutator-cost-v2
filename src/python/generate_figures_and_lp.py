"""Independent deterministic SciPy/HiGHS LP validation campaign and vector PDF figure generator.

Strictly separated from the zero-float exact verifier (verify_commutator_cost_v2.py).
All numerical summary statistics reported in the manuscript and figure legends are
formatted from the exact same saved JSON record to guarantee 1:1 consistency.
"""
from __future__ import annotations

import json
import pathlib
import numpy as np
from scipy.optimize import linprog
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.tri as mtri

from verify_commutator_cost_v2 import horn_triples_recursive, is_lidskii_triple


def build_lp_matrix(triples: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]], d: int):
    rows = []
    Ks = []
    for I, J, K in triples:
        row = np.zeros(d - 1, dtype=float)
        for i in I:
            if i <= d - 1:
                row[i - 1] -= 1.0
        for j in J:
            if j >= 2:
                row[d - j] += 1.0
        rows.append(row)
        Ks.append(K)
    mono = []
    for k in range(d - 2):
        r = np.zeros(d - 1, dtype=float)
        r[k] = -1.0
        r[k + 1] = 1.0
        mono.append(r)
    return np.vstack([np.array(rows), np.array(mono)]), Ks


def kappa4_formula(lam: np.ndarray) -> float:
    l1, l2, l3, l4 = lam
    return float(max(l1 - l3, l2 - l4, l1 - 2 * l2 - l3, l2 + 2 * l3 - l4))


def construct_d4_matrix(lam: np.ndarray) -> np.ndarray:
    l1, l2, l3, l4 = lam
    a, b, c = l1 - l2, l2 - l3, l3 - l4
    if a < c:
        J = np.eye(4)[::-1]
        lam_sharp = np.array([-l4, -l3, -l2, -l1])
        D = construct_d4_matrix(lam_sharp)
        return J @ D.T @ J
    C = np.zeros((4, 4), dtype=float)
    if a >= c + 2 * b:
        C[0, 3] = np.sqrt(max(0.0, 2 * l1))
        C[3, 2] = np.sqrt(max(0.0, -2 * (l2 + l3)))
        C[2, 1] = np.sqrt(max(0.0, -2 * l2))
        return C
    denom = l2 - l4
    if denom <= 0:
        return C
    x = max(0.0, -2 * l2 * (l2 + l3) / denom)
    y = max(0.0, 2 * l1 - x)
    z = max(0.0, 2 * l2 + x)
    w = max(0.0, -2 * l3 - z)
    C[0, 1] = np.sqrt(x)
    C[0, 3] = np.sqrt(y)
    C[1, 2] = np.sqrt(z)
    C[3, 2] = np.sqrt(w)
    return C


def solve_lp(A_ub, Ks, lam, d: int):
    mu = 2.0 * lam
    b_horn = np.array([-sum(mu[k - 1] for k in K) for K in Ks], dtype=float)
    b_ub = np.concatenate([b_horn, np.zeros(d - 2, dtype=float)])
    res = linprog(np.ones(d - 1), A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * (d - 1), method="highs")
    assert res.success, f"LP failed: {res.message}"
    return 0.5 * float(res.fun), res.x


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parents[2]
    fig_dir = repo_root / "paper" / "figures"
    data_dir = repo_root / "data"
    fig_dir.mkdir(parents=True, exist_ok=True)
    data_dir.mkdir(parents=True, exist_ok=True)

    # Build Horn LP matrices for d=4 and d=5
    t4_dict = horn_triples_recursive(4)
    t4_all = [tr for r in (1, 2, 3) for tr in t4_dict[r]]
    A4, K4 = build_lp_matrix(t4_all, 4)

    t5_dict = horn_triples_recursive(5)
    t5_all = [tr for r in (1, 2, 3, 4) for tr in t5_dict[r]]
    t5_lid = [tr for tr in t5_all if is_lidskii_triple(*tr)]
    t5_wl = [tr for tr in t5_all if is_lidskii_triple(*tr) or len(tr[0]) == 1 or len(tr[0]) == 4]
    assert len(t5_lid) == 56 and len(t5_wl) == 68
    A5_full, K5_full = build_lp_matrix(t5_all, 5)
    A5_lid, K5_lid = build_lp_matrix(t5_lid, 5)
    A5_wl, K5_wl = build_lp_matrix(t5_wl, 5)

    # 1. Deterministic N=768 campaign in d=4
    rng4 = np.random.default_rng(20260810)
    N4 = 768
    k_closed = np.zeros(N4)
    k_lp = np.zeros(N4)
    max_lp_err = 0.0
    max_ctor_res = 0.0
    max_norm_err = 0.0

    for idx in range(N4):
        gaps = rng4.exponential(scale=1.0, size=3)
        gaps /= gaps.sum()
        a, b, c = gaps
        lam = np.array([
            (3 * a + 2 * b + c) / 4,
            (-a + 2 * b + c) / 4,
            (-a - 2 * b + c) / 4,
            (-a - 2 * b - 3 * c) / 4,
        ])
        kf = kappa4_formula(lam)
        kl, _ = solve_lp(A4, K4, lam, 4)
        k_closed[idx] = kf
        k_lp[idx] = kl
        max_lp_err = max(max_lp_err, abs(kf - kl))

        C = construct_d4_matrix(lam)
        res_mat = np.linalg.norm(C @ C.T - C.T @ C - np.diag(2 * lam), ord="fro")
        max_ctor_res = max(max_ctor_res, float(res_mat))
        max_norm_err = max(max_norm_err, abs(0.5 * float(np.sum(C**2)) - kf))

    # 2. Deterministic N=768 campaign in d=5 (Horn vs Lidskii gap)
    rng5 = np.random.default_rng(20261205)
    N5 = 768
    k5_horn = np.zeros(N5)
    k5_lid = np.zeros(N5)
    k5_wl = np.zeros(N5)
    strict_gap_count = 0
    strict_wl_gap_count = 0
    max_d5_rel_gap = 0.0
    max_d5_wl_rel_gap = 0.0
    for idx in range(N5):
        gaps = rng5.exponential(scale=1.0, size=4)
        gaps /= gaps.sum()
        lam = np.array([sum(gaps[k:]) for k in range(4)] + [0.0])
        lam -= lam.mean()
        kh, _ = solve_lp(A5_full, K5_full, lam, 5)
        kl, _ = solve_lp(A5_lid, K5_lid, lam, 5)
        kw, _ = solve_lp(A5_wl, K5_wl, lam, 5)
        k5_horn[idx] = kh
        k5_lid[idx] = kl
        k5_wl[idx] = kw
        if kh - kl > 1e-9:
            strict_gap_count += 1
            max_d5_rel_gap = max(max_d5_rel_gap, (kh - kl) / kl)
        if kh - kw > 1e-9:
            strict_wl_gap_count += 1
            max_d5_wl_rel_gap = max(max_d5_wl_rel_gap, (kh - kw) / kw)

    lp_err_label = f"{max_lp_err:.2e}"
    ctor_res_label = f"{max_ctor_res:.2e}"

    campaign = {
        "d4_N": N4,
        "d4_seed": 20260810,
        "d4_max_lp_discrepancy": max_lp_err,
        "d4_max_lp_discrepancy_str": lp_err_label,
        "d4_max_constructor_residual": max_ctor_res,
        "d4_max_constructor_residual_str": ctor_res_label,
        "d4_max_norm_error": max_norm_err,
        "d5_N": N5,
        "d5_seed": 20261205,
        "d5_strict_non_lidskii_count": strict_gap_count,
        "d5_strict_non_lidskii_fraction": strict_gap_count / N5,
        "d5_max_relative_gap": max_d5_rel_gap,
        "d5_strict_non_weyl_lidskii_count": strict_wl_gap_count,
        "d5_strict_non_weyl_lidskii_fraction": strict_wl_gap_count / N5,
        "d5_max_weyl_lidskii_relative_gap": max_d5_wl_rel_gap,
    }
    (data_dir / "numerical_campaign.json").write_text(json.dumps(campaign, indent=2) + "\n", encoding="utf-8")

    # Configure clean publication-grade matplotlib style
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.linewidth": 0.8,
        "pdf.fonttype": 42,
    })

    # === FIGURE 1: Trace-norm tax and Four Horn Chambers on the gap simplex a+b+c=1 ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 4.1))
    # Barycentric coordinates: a -> (0,0), c -> (1,0), b -> (0.5, sqrt(3)/2)
    h = np.sqrt(3.0) / 2.0
    n_grid = 180
    xs, ys, taxes, ch_ids = [], [], [], []
    for i in range(n_grid + 1):
        for j in range(n_grid + 1 - i):
            k = n_grid - i - j
            a_v, b_v, c_v = i / n_grid, j / n_grid, k / n_grid
            lam = np.array([
                (3 * a_v + 2 * b_v + c_v) / 4,
                (-a_v + 2 * b_v + c_v) / 4,
                (-a_v - 2 * b_v + c_v) / 4,
                (-a_v - 2 * b_v - 3 * c_v) / 4,
            ])
            P = float(lam[lam > 0].sum())
            kf = kappa4_formula(lam)
            taxes.append(kf / P)
            if a_v >= c_v:
                ch_ids.append(2 if a_v >= c_v + 2 * b_v else 0)  # 0: L1 central, 2: L3 outer
            else:
                ch_ids.append(3 if c_v >= a_v + 2 * b_v else 1)  # 1: L2 central, 3: L4 outer
            xs.append(c_v + 0.5 * b_v)
            ys.append(b_v * h)

    tri = mtri.Triangulation(xs, ys)
    cf = ax1.tricontourf(tri, taxes, levels=np.linspace(1.0, 2.0, 21), cmap="viridis")
    # Overlay chamber boundaries on ax1
    def bary(a_v, b_v, c_v):
        return (c_v + 0.5 * b_v, b_v * h)
    # Walls: a=c (from b=1 to a=c=0.5); a=c+2b (from a=1 to b=1/3, a=2/3, c=0); c=a+2b (from c=1 to b=1/3, c=2/3, a=0)
    w_mid = [bary(0.5, 0.0, 0.5), bary(0.0, 1.0, 0.0)]
    w_up = [bary(1.0, 0.0, 0.0), bary(2/3, 1/3, 0.0)]
    w_lo = [bary(0.0, 0.0, 1.0), bary(0.0, 1/3, 2/3)]
    for ax in (ax1, ax2):
        ax.plot([0, 1, 0.5, 0], [0, 0, h, 0], color="black", lw=1.1)
        ax.text(-0.04, -0.05, r"$a=1$" + "\n" + r"$(3,-1,-1,-1)$", ha="center", va="top", fontsize=8)
        ax.text(1.04, -0.05, r"$c=1$" + "\n" + r"$(1,1,1,-3)$", ha="center", va="top", fontsize=8)
        ax.text(0.5, h + 0.03, r"$b=1\;\;(1,1,-1,-1)$", ha="center", va="bottom", fontsize=8.5)
        ax.set_aspect("equal")
        ax.axis("off")
        ax.set_xlim(-0.14, 1.14)
        ax.set_ylim(-0.14, h + 0.12)

    for seg in (w_mid, w_up, w_lo):
        ax1.plot([seg[0][0], seg[1][0]], [seg[0][1], seg[1][1]], color="white", ls="--", lw=1.0, alpha=0.85)
    cbar = fig.colorbar(cf, ax=ax1, fraction=0.045, pad=0.02, ticks=[1.0, 1.25, 1.5, 1.75, 2.0])
    cbar.set_label(r"$\kappa_4(F)/(\|F\|_1/2)$")
    ax1.set_title("Sharp trace-norm tax on $a+b+c=1$")

    # Right panel: exact polygonal chambers
    polys = [
        ([bary(0.0, 1.0, 0.0), bary(2/3, 1/3, 0.0), bary(0.5, 0.0, 0.5)], "#4c72b0", r"Central $L_1$ (rank 2)"),
        ([bary(0.0, 1.0, 0.0), bary(0.5, 0.0, 0.5), bary(0.0, 1/3, 2/3)], "#55a868", r"Central $L_2$ (rank 2)"),
        ([bary(1.0, 0.0, 0.0), bary(0.5, 0.0, 0.5), bary(2/3, 1/3, 0.0)], "#dd8452", r"Outer $L_3$ (rank 3)"),
        ([bary(0.0, 0.0, 1.0), bary(0.0, 1/3, 2/3), bary(0.5, 0.0, 0.5)], "#c44e52", r"Outer $L_4$ (rank 3)"),
    ]
    for pts, col, lab in polys:
        px, py = zip(*pts)
        ax2.fill(px, py, color=col, alpha=0.82, edgecolor="black", lw=0.9, label=lab)
    # Mark sign-paired symmetry axis and central 3/2 vertices
    ax2.plot([w_mid[0][0], w_mid[1][0]], [w_mid[0][1], w_mid[1][1]], color="#111111", lw=1.6, ls=":")
    p_cw1 = bary(2/3, 1/3, 0.0)
    p_cw2 = bary(0.0, 1/3, 2/3)
    ax2.scatter([p_cw1[0], p_cw2[0]], [p_cw1[1], p_cw2[1]], color="black", s=26, zorder=5)
    ax2.annotate(r"tax $=3/2$", xy=p_cw1, xytext=(p_cw1[0] - 0.24, p_cw1[1] + 0.06),
                 fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.7))
    ax2.annotate(r"tax $=3/2$", xy=p_cw2, xytext=(p_cw2[0] + 0.08, p_cw2[1] + 0.06),
                 fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.7))
    ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.05), ncol=2, frameon=False)
    ax2.set_title("Four Horn chambers and minimal optimal rank")
    fig.tight_layout()
    fig.savefig(fig_dir / "fig1_tax_and_chambers.pdf", bbox_inches="tight")
    plt.close(fig)

    # === FIGURE 2: Independent 41-inequality LP validation & optimal-rank transition ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    lo, hi = min(k_closed.min(), k_lp.min()), max(k_closed.max(), k_lp.max())
    ax1.plot([lo, hi], [lo, hi], color="#222222", lw=1.0, ls="--", label="Identity $y=x$")
    ax1.scatter(k_closed, k_lp, s=11, alpha=0.65, color="#2b6cb0", edgecolors="none",
                label=f"$N={N4}$ spectra\nmax error $= {lp_err_label}$")
    ax1.set_xlabel(r"Closed formula $\kappa_4(F)$ (Theorem 3.1)")
    ax1.set_ylabel(r"41-inequality Horn LP (SciPy/HiGHS)")
    ax1.set_title("Independent 41-inequality LP validation")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.9)
    ax1.grid(True, ls=":", alpha=0.45)

    # Right panel: transverse slice at b = 0.15, a+c = 0.85, t = a/(a+c) in [0, 1]
    ts = np.linspace(0.0, 1.0, 201)
    b_val = 0.15
    p_norm = np.zeros((len(ts), 3))
    for i, tv in enumerate(ts):
        a_v = (1.0 - b_val) * tv
        c_v = (1.0 - b_val) * (1.0 - tv)
        lam = np.array([
            (3 * a_v + 2 * b_v + c_v) / 4,
            (-a_v + 2 * b_v + c_v) / 4,
            (-a_v - 2 * b_v + c_v) / 4,
            (-a_v - 2 * b_v - 3 * c_v) / 4,
        ])
        _, p_vec = solve_lp(A4, K4, lam, 4)
        p_norm[i] = p_vec / p_vec.sum()

    # Exact rank-3 thresholds: c >= a + 2b => 1-t >= t + 2b/(1-b) => t <= (1-3b)/(2(1-b)) = 0.55/1.7 = 11/34
    t_lo = (1.0 - 3 * b_val) / (2 * (1.0 - b_val))
    t_hi = 1.0 - t_lo
    ax2.axvspan(0.0, t_lo, color="#f6ad55", alpha=0.22, label="Outer chambers (rank 3)")
    ax2.axvspan(t_hi, 1.0, color="#f6ad55", alpha=0.22)
    ax2.plot(ts, p_norm[:, 0], color="#1a365d", lw=1.8, label=r"$p_1 / \sum p_j$")
    ax2.plot(ts, p_norm[:, 1], color="#2f855a", lw=1.8, label=r"$p_2 / \sum p_j$")
    ax2.plot(ts, p_norm[:, 2], color="#c53030", lw=1.8, label=r"$p_3 / \sum p_j$")
    ax2.axvline(t_lo, color="#9c4221", ls="--", lw=0.9)
    ax2.axvline(t_hi, color="#9c4221", ls="--", lw=0.9)
    ax2.set_xlabel(r"$a/(a+c)$ at fixed $b = 0.15(a+b+c)$")
    ax2.set_ylabel(r"Normalized squared singular values")
    ax2.set_title("Optimal-rank transition across chambers")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-0.02, 0.72)
    ax2.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.9)
    ax2.grid(True, ls=":", alpha=0.45)
    fig.tight_layout()
    fig.savefig(fig_dir / "fig2_lp_and_rank_transition.pdf", bbox_inches="tight")
    plt.close(fig)

    # === FIGURE 3: Dimension-5 Lidskii-to-Horn phase transition and General-d Spike Tax ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.8))
    # Scale witness (4,4,-2,-3,-3) by 1/16? Or plot ratio kappa5_Horn / kappa5_Lidskii vs normalized spectra
    # Actually scatter (kappa5_Lid / P, kappa5_Horn / P) so scale-invariant and witness (4,4,-2,-3,-3) fits cleanly!
    # Wait: let's recompute normalized by P(F) for the 768 d=5 spectra!
    rng5b = np.random.default_rng(20261205)
    P5 = np.zeros(N5)
    for idx in range(N5):
        gaps = rng5b.exponential(scale=1.0, size=4)
        gaps /= gaps.sum()
        lam = np.array([sum(gaps[k:]) for k in range(4)] + [0.0])
        lam -= lam.mean()
        P5[idx] = float(lam[lam > 0].sum())

    x_wl_norm = k5_wl / P5
    y_horn_norm = k5_horn / P5
    has_gap = (k5_horn - k5_wl) > 1e-9
    ax1.plot([1.0, 2.55], [1.0, 2.55], color="#333333", ls="--", lw=1.0, label="No gap ($\\kappa_5 = \\kappa_5^{\\mathrm{WL}}$)")
    ax1.scatter(x_wl_norm[~has_gap], y_horn_norm[~has_gap], s=12, alpha=0.55, color="#4a5568", edgecolors="none",
                label=f"Weyl+Lidskii exact ({int((~has_gap).sum())}/{N5})")
    ax1.scatter(x_wl_norm[has_gap], y_horn_norm[has_gap], s=16, alpha=0.80, color="#c53030", edgecolors="none",
                label=f"Non-Weyl/Lidskii gap ({int(has_gap.sum())}/{N5})")
    # Exact witness (4, 4, -2, -3, -3): P=8, kappa_WL=10 -> 1.25, kappa_5=11 -> 1.375
    ax1.scatter([10 / 8], [11 / 8], s=70, color="#ecc94b", edgecolor="black", lw=1.1, zorder=6,
                label=r"Exact witness $(4,4,-2,-3,-3)$")
    ax1.annotate(r"$F_5$: $10/8 \to 11/8$" + "\n(gap $+10\\%$)", xy=(1.25, 1.375), xytext=(1.42, 1.15),
                 fontsize=8.0, arrowprops=dict(arrowstyle="->", lw=0.8, color="black"))
    ax1.set_xlabel(r"68-ineq. Weyl+Lidskii tax $\kappa_5^{\mathrm{WL}}(F) / P(F)$")
    ax1.set_ylabel(r"Exact Horn LP tax $\kappa_5(F) / P(F)$")
    ax1.set_title(r"$d=5$ Weyl+Lidskii to Horn transition ($N=768$)")
    ax1.set_xlim(0.98, 2.55)
    ax1.set_ylim(0.98, 2.55)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)
    ax1.grid(True, ls=":", alpha=0.45)

    # Right panel: General-d spike exact tax ratio kappa_d(spike_d)/P = d/2 and shift upper bound d-1
    ds = np.arange(2, 9)
    spike_tax = ds / 2.0
    shift_upper = ds - 1.0
    ax2.plot(ds, shift_upper, "s--", color="#718096", lw=1.4, ms=4.5, label=r"Weighted-shift bound $\kappa_d/P \leq d-1$ (Prop. 5.2)")
    ax2.plot(ds, spike_tax, "o-", color="#2b6cb0", lw=2.0, ms=6, label=r"Exact spike $\kappa_d(F_{\mathrm{spike}}^{(d)})/P = d/2$ (Prop. 5.2)")
    ax2.axhline(1.0, color="#2f855a", ls="--", lw=1.2, label=r"Universal lower bound $\kappa_d/P \geq 1$ (sign-paired)")
    ax2.axhline(1.5, color="#b7791f", ls=":", lw=1.3, label=r"$d=4$ central-chamber ceiling $3/2$ (Thm. 5.1)")
    ax2.scatter([4], [2.0], s=85, color="#c53030", zorder=6, label=r"$d=4$ global ceiling $2$ at $(3,-1,-1,-1)$")
    ax2.set_xlabel(r"Hilbert-space dimension $d$")
    ax2.set_ylabel(r"Trace-norm tax $\kappa_d(F) / (\|F\|_1/2)$")
    ax2.set_title(r"General-$d$ tax bracket $d/2 \leq \sup \kappa_d/P \leq d-1$")
    ax2.set_xticks(ds)
    ax2.set_ylim(0.7, 7.5)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)
    ax2.grid(True, ls=":", alpha=0.45)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig3_d5_lidskii_horn_gap.pdf", bbox_inches="tight")
    plt.close(fig)

    print(f"NUMERICAL CAMPAIGN & FIGURES COMPLETE:")
    print(f"  d=4 N={N4}: max_lp_err={lp_err_label}, max_ctor_res={ctor_res_label}")
    print(f"  d=5 N={N5}: strict non-Lidskii gap on {strict_gap_count}/{N5} ({100*strict_gap_count/N5:.1f}%), max rel gap={100*max_d5_rel_gap:.2f}%")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
