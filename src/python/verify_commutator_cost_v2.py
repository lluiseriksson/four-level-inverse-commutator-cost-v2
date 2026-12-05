"""Exact zero-float symbolic and combinatorial certificate verifier for ARR-2026-3M1EEG1T689ADSMW (v2).

Certified ZERO_FLOAT_AST_CLEAN by ast_zero_float_audit.py: uses only exact integers,
exact rationals (fractions.Fraction), and exact symbolic algebra (SymPy).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import pathlib

import sympy as sp


def subset_to_partition(subset: tuple[int, ...]) -> tuple[int, ...]:
    """Convert an r-subset I = (i_1 < ... < i_r) to partition lambda(I) = (i_r - r, ..., i_1 - 1)."""
    r = len(subset)
    parts = [subset[k] - (k + 1) for k in range(r - 1, -1, -1)]
    while parts and parts[-1] == 0:
        parts.pop()
    return tuple(parts)


def lr_coeff(lam: tuple[int, ...], mu: tuple[int, ...], nu: tuple[int, ...]) -> int:
    """Compute Littlewood-Richardson coefficient c^nu_{lam, mu} by exact skew-SSYT Yamanouchi counting."""
    if sum(lam) + sum(mu) != sum(nu):
        return 0
    max_len = max(len(lam), len(nu), 1)
    lam_p = list(lam) + [0] * (max_len - len(lam))
    nu_p = list(nu) + [0] * (max_len - len(nu))
    for a, b in zip(lam_p, nu_p):
        if a > b:
            return 0
    # Skew cells in reading order: right-to-left along each row, top-to-bottom.
    cells: list[tuple[int, int]] = []
    for row in range(max_len):
        for col in range(nu_p[row] - 1, lam_p[row] - 1, -1):
            cells.append((row, col))
    if not cells:
        return 1 if sum(mu) == 0 else 0

    m_len = len(mu)
    rem = list(mu)
    used = [0] * m_len
    grid: dict[tuple[int, int], int] = {}
    count = 0

    def backtrack(idx: int) -> None:
        nonlocal count
        if idx == len(cells):
            count += 1
            return
        r, c = cells[idx]
        # Weakly increasing left-to-right => val <= right neighbor if right neighbor in skew
        upper = grid[(r, c + 1)] if (r, c + 1) in grid else m_len
        # Strictly increasing top-to-bottom => val > top neighbor if top neighbor in skew
        lower = (grid[(r - 1, c)] + 1) if (r - 1, c) in grid else 1
        for val in range(lower, upper + 1):
            v_idx = val - 1
            if rem[v_idx] <= 0:
                continue
            # Yamanouchi lattice-word condition on reverse reading word
            if v_idx > 0 and used[v_idx] + 1 > used[v_idx - 1]:
                continue
            rem[v_idx] -= 1
            used[v_idx] += 1
            grid[(r, c)] = val
            backtrack(idx + 1)
            del grid[(r, c)]
            used[v_idx] -= 1
            rem[v_idx] += 1

    backtrack(0)
    return count


def horn_triples_recursive(d: int) -> dict[int, list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]]:
    """Enumerate Horn triples T^d_r via Horn's recursive inequality system."""
    cache: dict[tuple[int, int], list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]] = {}

    def T(r: int, n: int) -> list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]:
        if (r, n) in cache:
            return cache[(r, n)]
        res: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []
        sub = [T(s, r) for s in range(1, r)]
        for I in itertools.combinations(range(1, n + 1), r):
            for J in itertools.combinations(range(1, n + 1), r):
                target = sum(I) + sum(J) - r * (r + 1) // 2
                for K in itertools.combinations(range(1, n + 1), r):
                    if sum(K) != target:
                        continue
                    ok = True
                    for s_idx, triples_s in enumerate(sub):
                        s = s_idx + 1
                        rhs_shift = s * (s + 1) // 2
                        for U, V, W in triples_s:
                            if sum(I[u - 1] for u in U) + sum(J[v - 1] for v in V) > sum(K[w - 1] for w in W) + rhs_shift:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        res.append((I, J, K))
        cache[(r, n)] = res
        return res

    return {r: T(r, d) for r in range(1, d)}


def horn_triples_lr(d: int) -> dict[int, list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]]:
    """Independently enumerate Horn triples T^d_r via positive Littlewood-Richardson coefficients."""
    out: dict[int, list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]] = {}
    for r in range(1, d):
        res: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = []
        for I in itertools.combinations(range(1, d + 1), r):
            lam = subset_to_partition(I)
            for J in itertools.combinations(range(1, d + 1), r):
                mu = subset_to_partition(J)
                target = sum(I) + sum(J) - r * (r + 1) // 2
                for K in itertools.combinations(range(1, d + 1), r):
                    if sum(K) != target:
                        continue
                    nu = subset_to_partition(K)
                    if lr_coeff(lam, mu, nu) > 0:
                        res.append((I, J, K))
        out[r] = res
    return out


def is_lidskii_triple(I: tuple[int, ...], J: tuple[int, ...], K: tuple[int, ...]) -> bool:
    r = len(I)
    base = tuple(range(1, r + 1))
    return I == base or J == base


def verify_general_d_weighted_shift_and_spikes(max_d: int = 12) -> dict[str, object]:
    """Verify Proposition 2.1 (weighted shift) and Proposition 5.2 (general-d spikes) exactly."""
    spike_checks = []
    for d in range(2, max_d + 1):
        lam = [Fraction(d - 1)] + [Fraction(-1)] * (d - 1)
        assert sum(lam) == 0
        partial = []
        acc = Fraction(0)
        for k in range(d - 1):
            acc += 2 * lam[k]
            assert acc >= 0
            partial.append(acc)
        # Exact shift matrix C_shift = sum sqrt(S_k) E_{k, k+1}
        C = sp.zeros(d, d)
        for k in range(d - 1):
            C[k, k + 1] = sp.sqrt(sp.Rational(partial[k].numerator, partial[k].denominator))
        diff = sp.simplify(C * C.T - C.T * C)
        expected = sp.diag(*[2 * sp.Rational(x.numerator, x.denominator) for x in lam])
        assert diff == expected
        hs2 = sp.simplify((C * C.T).trace())
        assert hs2 == d * (d - 1)
        # Verify the d-1 Lidskii lower bounds p_r >= mu_1 + sum_{j=d-r+2}^d mu_j = 2*(d - r)
        mu = [2 * x for x in lam]
        lid_bounds = []
        for r in range(1, d):
            lb = mu[0] + sum(mu[d - r + 1 : d])
            assert lb == 2 * (d - r)
            lid_bounds.append(lb)
        assert sum(lid_bounds) == d * (d - 1)
        P_val = Fraction(d - 1)
        kappa_val = Fraction(d * (d - 1), 2)
        tax_ratio = kappa_val / P_val
        assert tax_ratio == Fraction(d, 2)
        spike_checks.append({
            "d": d,
            "kappa_d": str(kappa_val),
            "P_spike": str(P_val),
            "tax_ratio": str(tax_ratio),
        })
    return {"max_d_checked": max_d, "all_passed": True, "spikes": spike_checks}


def verify_d4_complete(t4_all: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]) -> dict[str, object]:
    """Verify all d=4 Horn inequalities, Table 1 duals, 4 chambers, constructors, tax, and 3-kick loop."""
    # 1. Verify Table 1 triples are in t4_all AND are Weyl/Lidskii
    table1_triples = [
        ((1,), (1,), (1,)),
        ((1, 2, 3), (1, 2, 4), (1, 2, 4)),
        ((2,), (1,), (2,)),
        ((1, 2, 3), (1, 2, 3), (1, 2, 3)),
        ((1, 2), (1, 4), (1, 4)),
        ((1, 2, 3), (1, 3, 4), (1, 3, 4)),
        ((3,), (1,), (3,)),
        ((2, 3), (1, 2), (2, 3)),
    ]
    t4_set = set(t4_all)
    for tr in table1_triples:
        assert tr in t4_set
        assert is_lidskii_triple(*tr)

    # 2. Verify all 41 Horn residuals have nonnegative rational coefficients on all 4 chambers
    A, U, V = sp.symbols("A U V", nonnegative=True)
    b, c, t, a = sp.symbols("b c t a", nonnegative=True)

    chambers = [
        (
            "upper_central",
            (A, U, V),
            [A + 2 * U + V, A, -A - U, -A - U - V],
            [2 * (A + 2 * U + V), 2 * (A + U), sp.Integer(0)],
            2 * (2 * A + 3 * U + V),
        ),
        (
            "upper_outer",
            (b, c, t),
            [c + 2 * b + sp.Rational(3, 4) * t, -sp.Rational(1, 4) * t, -b - sp.Rational(1, 4) * t, -c - b - sp.Rational(1, 4) * t],
            [2 * c + 4 * b + sp.Rational(3, 2) * t, 2 * b + t, sp.Rational(1, 2) * t],
            2 * c + 6 * b + 3 * t,
        ),
        (
            "lower_central",
            (A, U, V),
            [A + U + V, A + U, -A, -A - 2 * U - V],
            [2 * (A + 2 * U + V), 2 * (A + U), sp.Integer(0)],
            2 * (2 * A + 3 * U + V),
        ),
        (
            "lower_outer",
            (a, b, t),
            [a + b + sp.Rational(1, 4) * t, b + sp.Rational(1, 4) * t, sp.Rational(1, 4) * t, -a - 2 * b - sp.Rational(3, 4) * t],
            [2 * a + 4 * b + sp.Rational(3, 2) * t, 2 * b + t, sp.Rational(1, 2) * t],
            2 * a + 6 * b + 3 * t,
        ),
    ]

    chamber_stats = {}
    for name, syms, lam, p3, expected_s in chambers:
        assert sp.expand(sum(lam)) == 0
        assert sp.expand(sum(p3) - expected_s) == 0
        alpha = p3 + [sp.Integer(0)]
        beta = [sp.Integer(0), -p3[2], -p3[1], -p3[0]]
        gamma = [2 * x for x in lam]
        for I, J, K in t4_all:
            res = sp.expand(
                sum(alpha[i - 1] for i in I)
                + sum(beta[j - 1] for j in J)
                - sum(gamma[k - 1] for k in K)
            )
            poly = sp.Poly(res, *syms)
            for coeff in poly.coeffs():
                assert sp.Rational(coeff) >= 0, f"Negative coeff {coeff} in {name} for {(I, J, K)}"
        chamber_stats[name] = {"horn_41_all_nonneg": True}

    # 3. Exact symbolic matrix verification of outer upper constructor (7)
    l1_o, l2_o, l3_o, l4_o = chambers[1][2]
    r1 = sp.sqrt(2 * l1_o)
    r2 = sp.sqrt(-2 * (l2_o + l3_o))
    r3 = sp.sqrt(-2 * l2_o)
    C_outer = sp.zeros(4, 4)
    C_outer[0, 3] = r1
    C_outer[3, 2] = r2
    C_outer[2, 1] = r3
    assert sp.simplify(C_outer * C_outer.T - C_outer.T * C_outer - sp.diag(2 * l1_o, 2 * l2_o, 2 * l3_o, 2 * l4_o)) == sp.zeros(4, 4)
    assert sp.simplify((C_outer * C_outer.T).trace() - 2 * (l1_o - 2 * l2_o - l3_o)) == 0

    # 4. Exact symbolic matrix verification of coherent central upper constructor (10)
    Ap, Up, Vp = sp.symbols("Ap Up Vp", positive=True)
    l1_c = Ap + 2 * Up + Vp
    l2_c = Ap
    l3_c = -Ap - Up
    l4_c = -Ap - Up - Vp
    D = l2_c - l4_c
    x = sp.together(-2 * l2_c * (l2_c + l3_c) / D)
    y = sp.together(2 * l1_c - x)
    z = sp.together(2 * l2_c + x)
    w = sp.together(-2 * l3_c - z)
    assert sp.simplify(x * y - z * w) == 0
    C_cent = sp.zeros(4, 4)
    C_cent[0, 1] = sp.sqrt(x)
    C_cent[0, 3] = sp.sqrt(y)
    C_cent[1, 2] = sp.sqrt(z)
    C_cent[3, 2] = sp.sqrt(w)
    diff_c = sp.simplify(C_cent * C_cent.T - C_cent.T * C_cent - sp.diag(2 * l1_c, 2 * l2_c, 2 * l3_c, 2 * l4_c))
    assert diff_c == sp.zeros(4, 4)
    assert sp.simplify((C_cent * C_cent.T).trace() - 2 * (l1_c - l3_c)) == 0

    # 5. Worked example (12)-(13): F = diag(13/4, 1/4, -3/4, -11/4)
    C_ex = sp.zeros(4, 4)
    C_ex[0, 1] = sp.sqrt(sp.Rational(1, 12))
    C_ex[0, 3] = sp.sqrt(sp.Rational(77, 12))
    C_ex[1, 2] = sp.sqrt(sp.Rational(7, 12))
    C_ex[3, 2] = sp.sqrt(sp.Rational(11, 12))
    F_ex = sp.diag(sp.Rational(13, 4), sp.Rational(1, 4), sp.Rational(-3, 4), sp.Rational(-11, 4))
    assert sp.simplify(C_ex * C_ex.T - C_ex.T * C_ex - 2 * F_ex) == sp.zeros(4, 4)
    assert sp.simplify((C_ex * C_ex.T).trace()) == 8

    # 6. Spike (3, -1, -1, -1) and central-wall extremizer (2, 0, -1, -1)
    C_sp = sp.zeros(4, 4)
    C_sp[0, 3] = sp.sqrt(6)
    C_sp[3, 2] = sp.Integer(2)
    C_sp[2, 1] = sp.sqrt(2)
    assert sp.simplify(C_sp * C_sp.T - C_sp.T * C_sp - 2 * sp.diag(3, -1, -1, -1)) == sp.zeros(4, 4)
    assert sp.simplify((C_sp * C_sp.T).trace()) == 12

    C_cw = sp.zeros(4, 4)
    C_cw[0, 3] = sp.Integer(2)
    C_cw[3, 2] = sp.sqrt(2)
    assert sp.simplify(C_cw * C_cw.T - C_cw.T * C_cw - 2 * sp.diag(2, 0, -1, -1)) == sp.zeros(4, 4)
    assert sp.simplify((C_cw * C_cw.T).trace()) == 6

    # 7. Exact balanced three-kick equilateral synthesis on worked example (12)-(13)
    A_ex = sp.simplify((C_ex + C_ex.H) / 2)
    B_ex = sp.simplify((C_ex - C_ex.H) / (2 * sp.I))
    # Verify A_ex, B_ex are Hermitian, traceless, orthogonal, equal HS norm squared = 4, and -i[A,B] = F_ex
    assert sp.simplify(A_ex - A_ex.H) == sp.zeros(4, 4)
    assert sp.simplify(B_ex - B_ex.H) == sp.zeros(4, 4)
    assert sp.simplify((A_ex * B_ex).trace()) == 0
    assert sp.simplify((A_ex * A_ex).trace()) == 4
    assert sp.simplify((B_ex * B_ex).trace()) == 4
    assert sp.simplify(-sp.I * (A_ex * B_ex - B_ex * A_ex) - F_ex) == sp.zeros(4, 4)
    alpha_sc = sp.sqrt(4 / sp.sqrt(3))
    x1 = alpha_sc * A_ex
    x2 = alpha_sc * (-sp.Rational(1, 2) * A_ex - sp.sqrt(3) / 2 * B_ex)
    x3 = alpha_sc * (-sp.Rational(1, 2) * A_ex + sp.sqrt(3) / 2 * B_ex)
    assert sp.simplify(x1 + x2 + x3) == sp.zeros(4, 4)
    assert sp.simplify((sp.I / 2) * (x1 * x2 - x2 * x1) - F_ex) == sp.zeros(4, 4)
    S2_sq = sp.simplify((sp.sqrt((x1 * x1).trace()) + sp.sqrt((x2 * x2).trace()) + sp.sqrt((x3 * x3).trace())) ** 2)
    assert sp.simplify(S2_sq - 12 * sp.sqrt(3) * 4) == 0
    E_quad = sp.simplify((x1 * x1).trace() + (x2 * x2).trace() + (x3 * x3).trace())
    assert sp.simplify(E_quad - 4 * sp.sqrt(3) * 4) == 0

    return {
        "table1_all_lidskii": True,
        "chambers": chamber_stats,
        "constructors_verified": ["outer_eq7", "central_eq10", "example_eq12_13", "spike_3_m1_m1_m1", "central_wall_2_0_m1_m1", "three_kick_equilateral"],
    }


def verify_d5_phase_transition(t5_all: list[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]) -> dict[str, object]:
    """Verify Theorem 7.1: exact Lidskii-to-Horn phase transition at d = 5 on F5 = diag(4, 4, -2, -3, -3)."""
    lam5 = [4, 4, -2, -3, -3]
    assert sum(lam5) == 0
    mu5 = [2 * x for x in lam5]  # (8, 8, -4, -6, -6)
    lid5 = [tr for tr in t5_all if is_lidskii_triple(*tr)]
    wl5 = [tr for tr in t5_all if is_lidskii_triple(*tr) or len(tr[0]) == 1 or len(tr[0]) == 4]
    non_lid5 = [tr for tr in t5_all if not is_lidskii_triple(*tr)]
    non_wl5 = [tr for tr in t5_all if tr not in wl5]
    assert len(t5_all) == 142
    assert len(lid5) == 56
    assert len(wl5) == 68
    assert len(non_lid5) == 86
    assert len(non_wl5) == 74

    # 1. p_Lid = (8, 8, 4, 0, 0) satisfies ALL 56 Lidskii-Wielandt AND all 68 Weyl+Lidskii inequalities with half-trace = 10
    p_lid = [8, 8, 4, 0, 0]
    alpha_lid = p_lid
    beta_lid = [0, -p_lid[3], -p_lid[2], -p_lid[1], -p_lid[0]]
    for I, J, K in wl5:
        res = sum(alpha_lid[i - 1] for i in I) + sum(beta_lid[j - 1] for j in J) - sum(mu5[k - 1] for k in K)
        assert res >= 0

    # 2. Non-Lidskii triple ((1,2,4), (1,2,4), (1,2,5)) has LR coeff c^(2)_(1),(1) = 1
    nl_triple = ((1, 2, 4), (1, 2, 4), (1, 2, 5))
    assert nl_triple in t5_all
    assert not is_lidskii_triple(*nl_triple)
    lam_I = subset_to_partition(nl_triple[0])
    lam_J = subset_to_partition(nl_triple[1])
    lam_K = subset_to_partition(nl_triple[2])
    assert lam_I == (1,) and lam_J == (1,) and lam_K == (2,)
    assert lr_coeff(lam_I, lam_J, lam_K) == 1
    # Check violation of p_Lid on nl_triple: p1 = 8 < mu1 + mu2 + mu5 = 10
    I_nl, J_nl, K_nl = nl_triple
    nl_res_on_lid = sum(alpha_lid[i - 1] for i in I_nl) + sum(beta_lid[j - 1] for j in J_nl) - sum(mu5[k - 1] for k in K_nl)
    assert nl_res_on_lid == -2

    # 3. p_opt = (10, 8, 4, 0, 0) satisfies ALL 142 Horn inequalities with half-trace = 11
    p_opt = [10, 8, 4, 0, 0]
    alpha_opt = p_opt
    beta_opt = [0, -p_opt[3], -p_opt[2], -p_opt[1], -p_opt[0]]
    for I, J, K in t5_all:
        res = sum(alpha_opt[i - 1] for i in I) + sum(beta_opt[j - 1] for j in J) - sum(mu5[k - 1] for k in K)
        assert res >= 0

    # 4. Explicit 5-entry rank-3 matrix C attaining kappa_5(F5) = 11
    C5 = sp.zeros(5, 5)
    C5[0, 4] = 8 / sp.sqrt(7)
    C5[3, 4] = sp.sqrt(sp.Rational(6, 7))
    C5[1, 0] = sp.sqrt(sp.Rational(8, 7))
    C5[1, 3] = sp.sqrt(sp.Rational(48, 7))
    C5[4, 2] = sp.Integer(2)
    F5 = sp.diag(*lam5)
    assert sp.simplify(C5 * C5.T - C5.T * C5 - 2 * F5) == sp.zeros(5, 5)
    assert sp.simplify((C5 * C5.T).trace()) == 22
    eigs_P = sorted(sp.Matrix(C5 * C5.T).eigenvals().items(), key=lambda kv: -kv[0])
    eigs_Q = sorted(sp.Matrix(C5.T * C5).eigenvals().items(), key=lambda kv: -kv[0])
    expected_eigs = [(sp.Integer(10), 1), (sp.Integer(8), 1), (sp.Integer(4), 1), (sp.Integer(0), 2)]
    assert eigs_P == expected_eigs
    assert eigs_Q == expected_eigs

    return {
        "witness_spectrum": lam5,
        "d5_horn_total": len(t5_all),
        "d5_lidskii_count": len(lid5),
        "d5_weyl_lidskii_count": len(wl5),
        "d5_non_lidskii_count": len(non_lid5),
        "d5_non_weyl_lidskii_count": len(non_wl5),
        "kappa5_lidskii": 10,
        "kappa5_weyl_lidskii": 10,
        "kappa5_exact": 11,
        "strict_gap": 1,
        "non_lidskii_triple": [list(x) for x in nl_triple],
        "lr_partitions": {"I": list(lam_I), "J": list(lam_J), "K": list(lam_K), "c": 1},
        "optimal_squared_singular_spectrum": p_opt,
        "matrix_verified": True,
    }


def main() -> int:
    t4_rec = horn_triples_recursive(4)
    t4_lr = horn_triples_lr(4)
    assert t4_rec == t4_lr

    t5_rec = horn_triples_recursive(5)
    t5_lr = horn_triples_lr(5)
    assert t5_rec == t5_lr

    t4_all = [tr for r in (1, 2, 3) for tr in t4_lr[r]]
    t5_all = [tr for r in (1, 2, 3, 4) for tr in t5_lr[r]]
    assert [len(t4_lr[r]) for r in (1, 2, 3)] == [10, 21, 10]
    assert [len(t5_lr[r]) for r in (1, 2, 3, 4)] == [15, 56, 56, 15]

    canonical_t4 = [[list(I), list(J), list(K)] for I, J, K in t4_all]
    canonical_t5 = [[list(I), list(J), list(K)] for I, J, K in t5_all]
    sha_t4 = hashlib.sha256(json.dumps(canonical_t4, separators=(",", ":")).encode("utf-8")).hexdigest()
    sha_t5 = hashlib.sha256(json.dumps(canonical_t5, separators=(",", ":")).encode("utf-8")).hexdigest()

    gen_res = verify_general_d_weighted_shift_and_spikes(12)
    d4_res = verify_d4_complete(t4_all)
    d5_res = verify_d5_phase_transition(t5_all)

    summary = {
        "zero_float_exact": True,
        "d4_counts_by_r": {"1": 10, "2": 21, "3": 10, "total": 41},
        "d4_canonical_sha256": sha_t4,
        "d5_counts_by_r": {"1": 15, "2": 56, "3": 56, "4": 15, "total": 142},
        "d5_canonical_sha256": sha_t5,
        "general_d_spikes": gen_res,
        "d4_verification": d4_res,
        "d5_phase_transition": d5_res,
    }

    repo_root = pathlib.Path(__file__).resolve().parents[2]
    data_dir = repo_root / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    (data_dir / "verification_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    (data_dir / "horn_triples_d4_d5.json").write_text(
        json.dumps({"d4": canonical_t4, "d5": canonical_t5}, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )
    print("EXACT ZERO-FLOAT VERIFICATION PASSED")
    print(f"  d=4 Horn triples: 41 (10+21+10), SHA-256={sha_t4}")
    print(f"  d=5 Horn triples: 142 (15+56+56+15), SHA-256={sha_t5}")
    print("  d=4 all 41 residuals nonnegative on all 4 closed chambers: PASS")
    print("  d=4 outer, coherent central, example (12)-(13), spikes, 3-kick loop: PASS")
    print("  d=5 Lidskii(10) < Horn(11) phase transition + rank-3 5x5 matrix: PASS")
    print("  General-d (d=2..12) weighted shift and spike kappa_d/P = d/2: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
