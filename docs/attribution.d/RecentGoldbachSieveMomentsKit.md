# RecentGoldbachSieveMomentsKit

Independent pure-Mathlib Lean 4.36.0 formalization (with targeted `Mathlib.*` imports)
of five reusable analytic and combinatorial number-theory bridges distilled from
uncollected October–December 2026 `math.NT` preprints.

本模块从 2026 年 10–12 月尚未收录的 5 篇 arXiv `math.NT` 前沿预印本中提炼并独立形式化五组纯 Mathlib 通用引理，采用精准 `Mathlib.*` 子模块导入以降低编译内存与耗时。

## Attribution and literature provenance

All Lean definitions and proofs in this module are newly written pure-Mathlib
formalizations under the repository's Apache-2.0 license (no third-party Lean files or
upstream proof code were copied). Every paper below was verified against the official
arXiv Atom API (`export.arxiv.org`) on 2026-12-08 (summary table in
[RECENT_NT_PAPERS_2026Q4_ADDENDUM.md](../RECENT_NT_PAPERS_2026Q4_ADDENDUM.md)):

- **Li–Liu `(1 + α)` explicit Goldbach–Chen framework and all-range gluing**:
  Zihao Guo, Nero Ziyu Li, Zhengwang Luo, Zihao Shen, Ziang Yan,
  *An explicit threshold for (1+1.70) in Goldbach's problem and a bound for all even integers*,
  [arXiv:2612.04463](https://arxiv.org/abs/2612.04463) (2026-12-02).
- **Fourth-moment (`L⁴`) exceptional-set and dual sum/difference transfer**:
  Huixi Li, Zhixin Liu,
  *Fourth moments of prime exponential sums and exceptional sets for sums and differences of primes*,
  [arXiv:2610.26756](https://arxiv.org/abs/2610.26756) (2026-10-19).
- **Polynomial-value Goldbach exceptional-set exponents and sparse `L²` transfer**:
  I. Althöfer, D. Chen, A. Perelli, J. Pintz,
  *The exceptional set of Goldbach numbers among polynomial values*,
  [arXiv:2611.09386](https://arxiv.org/abs/2611.09386) (2026-11-06).
- **Inverse Goldbach finite `k`-fold sumsets and symmetric-difference bounds**:
  Paolo Leonetti,
  *On the inverse Goldbach problem*,
  [arXiv:2610.15758](https://arxiv.org/abs/2610.15758) (2026-10-11).
- **Short-interval exponent hierarchy and finite-endpoint piecewise-linear positivity reduction**:
  Kaisa Matomäki, Mayank Pandey, Javier Pliego, Joni Teräväinen, Mengdi Wang,
  *Higher order uniformity of the primes and cancellation of the Möbius function in shorter intervals*,
  [arXiv:2610.09567](https://arxiv.org/abs/2610.09567) (2026-10-07).

## API and scope

See the [module](../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean)
and [example](../../lean/Examples/RecentGoldbachSieveMomentsKitDemo.lean).
All declarations live in `GoldbachCircleToolkit.RecentGoldbachSieveMoments`.

- **Section 1**: `SatisfiesOnePlusAlpha`, `satisfiesOnePlusAlpha_of_goldbach`, `satisfiesOnePlusAlpha_mono`, `satisfiesOnePlusAlpha_two_of_semiprime`, `satisfiesOnePlusAlpha_of_factor_power_bound`, `satisfiesOnePlusAlpha_uniform_of_split`.
- **Section 2**: `exceptional_set_l4_half_card_le`, `exceptional_set_l4_zero_card_le`, `sq_l2_moment_le_card_mul_l4_moment`, `dual_sum_diff_l4_exceptional_card_le`.
- **Section 3**: `polyGoldbachExp`, `polyGoldbachExp_two`, `polyGoldbachExp_three`, `polyGoldbachExp_four`, `polyGoldbachExp_ge_five`, `polyGoldbachExp_lt_one`, `polyGoldbachExp_ge_half`, `polyGoldbachExp_strictMono`, `sparse_poly_exceptional_card_le`.
- **Section 4**: `sumsetTrunc`, `card_sumsetTrunc_le_mul`, `kFoldSumset`, `card_kFoldSumset_filter_le_prod`, `card_le_add_card_symmDiff`, `inverse_goldbach_lower_from_upper`, `symmDiff_card_ge_of_density_defect`.
- **Section 5**: `short_interval_exponent_hierarchy`, `affine_pos_on_Icc_of_endpoints`, `finite_affine_min_pos_on_Icc_iff`, `short_interval_cancellation_of_model_close`.

## Model, review and validation

- Model: `gemini-4-neon`.
- Harness: `antigravity`.
- Human review: publication scope authorized; no human line-by-line proof review claimed.
- Compiled and axiom-audited locally against pinned Lean `4.36.0` + Mathlib (only standard `[propext, Classical.choice, Quot.sound]`), plus `main_guard.py`, `check_tool_catalog.py`, `check_links.py`, and `unittest`.
