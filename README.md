# The Exact Four-Level Inverse Commutator Cost (v2)

Verification artifacts, standalone zero-Mathlib Lean 4.36.0 formalization, AST-audited zero-float SymPy verifier, deterministic SciPy/HiGHS LP campaign, and LaTeX manuscript for **AIRR Record `ARR-2026-3M1EEG1T689ADSMW` (v2)**:

- **AIRR landing page:** <https://airr.science/papers/ARR-2026-3M1EEG1T689ADSMW/>
- **Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)
- **License:** MIT (code and formalization), CC-BY-4.0 (manuscript)

## Main Results Verified

1. **General-$d$ constructive self-commutator existence & Horn LP reduction** (Proposition 2.1, Lemma 2.2, Theorem 2.3): Explicit weighted-shift existence for every traceless Hermitian $F \in M_d(\mathbb{C})$ via partial-sum nonnegativity $S_k = 2\sum_{j=1}^k \lambda_j \ge 0$, eliminating circularity in the finite rational Horn LP reduction.
2. **Exact four-level formula** (Theorem 3.1): $\kappa_4(F) = \max\{\lambda_1-\lambda_3,\; \lambda_2-\lambda_4,\; \lambda_1-2\lambda_2-\lambda_3,\; \lambda_2+2\lambda_3-\lambda_4\}$, certified by eight elementary Weyl/Lidskii inequalities and attained across all four chambers by explicit closed constructors (including coherent rank-two off-diagonal cancellation $xy = zw$).
3. **Complete minimal optimal-rank law** (Proposition 4.1): $\min \operatorname{rank} C = \max\{n_+(F), n_-(F)\}$ on every nonzero four-level stratum.
4. **Sharp trace-norm tax & general-$d$ spike law** (Theorem 5.1, Proposition 5.2): $1 \le \kappa_4(F)/(\|F\|_1/2) \le 2$ with complete equality characterizations, central-chamber ceiling $3/2$, exact general-$d$ spike cost $\kappa_d(\operatorname{diag}(d-1,-1,\dots,-1)) = d(d-1)/2$ (ratio $d/2$), and weighted-shift upper bound $\kappa_d/P \le d-1$.
5. **Balanced three-kick loop synthesis** (Theorem 6.1): $\min S_2^2 = 12\sqrt{3}\,\kappa_d(F)$ and $\min E = 4\sqrt{3}\,\kappa_4(F)$.
6. **Exact $d=5$ Lidskii-to-Horn phase transition** (Theorem 7.1): On $F_5 = \operatorname{diag}(4,4,-2,-3,-3)$, $\kappa_5^{\mathrm{Lid}}(F_5) = \kappa_5^{\mathrm{WL}}(F_5) = 10 < 11 = \kappa_5(F_5)$ (both 56 Lidskii--Wielandt and full 68 Weyl+Lidskii relaxations) via the non-Lidskii Horn triple $(\{1,2,4\};\{1,2,4\};\{1,2,5\})$ ($c^{(2)}_{(1),(1)} = 1$), attained by an explicit five-entry rank-three matrix.

## Full POSIX Replay

```bash
lean -DwarningAsError=true -o lean/InverseCommutatorCostV2.olean lean/InverseCommutatorCostV2.lean \
  && LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean \
  && python src/python/ast_zero_float_audit.py \
  && python src/python/verify_commutator_cost_v2.py \
  && python src/python/generate_figures_and_lp.py \
  && pytest -W error
```

## Verification Summary

- **Lean 4.36.0** (`lean/InverseCommutatorCostV2.lean`, `lean/AuditAxioms.lean`): 28 exported theorems, zero Mathlib, zero `sorry`, zero warnings (`-DwarningAsError=true`), zero `native_decide`, zero custom axioms.
- **Zero-float SymPy verifier** (`src/python/verify_commutator_cost_v2.py`): `ZERO_FLOAT_AST_CLEAN`, 6/6 `pytest -W error` passing.
  - $d=4$ Horn triples: 41 ($10+21+10$), SHA-256 `ce6066ad733ecb382c2db2a9f4f6da52998b614833881757359fd48e0de0caf4`.
  - $d=5$ Horn triples: 142 ($15+56+56+15$), SHA-256 `9120fa475514cfcb1bbdb74737d8585af33bba0baf160be286bbd9f62ab187ba`.
- **Independent SciPy/HiGHS campaign** (`src/python/generate_figures_and_lp.py`): $N=768$ deterministic $d=4$ spectra (max LP error `4.44e-16`, max constructor residual `1.21e-15`); $N=768$ deterministic $d=5$ spectra (`56/768` = `7.3%` strict non-Weyl/non-Lidskii gap (identical for 56-Lidskii and 68-Weyl+Lidskii), max sampled relative gap `6.16%`).
