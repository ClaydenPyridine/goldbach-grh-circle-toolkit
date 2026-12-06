# Red2SwitchingAndAnalyticToolsKit

Independent pure-Mathlib Lean 4.36.0 formalization of five reusable combinatorial,
sieve-switching, explicit Chebyshev-smoothing, local-spacing Hilbert diagonal energy,
and primorial sieve-free toolkits distilled from the ProofMesh RED2 collaborative
campaign (`L-goldbach-liouville-red2-missed-target` and `L-goldbach-red2-primorial-sievefree`).

本模块将 ProofMesh 红2协同形式化实战中沉淀出的五组高复用、纯 Mathlib 通用数学工具抽提为独立模块，服务于陈景润 $1+2$ 定理、Buchstab 切换筛、显式素数定理围道估计与 Montgomery–Vaughan 局部间距 Hilbert / 大筛法底座。

## Provenance and community attribution

All Lean definitions and proofs in this module are clean, general-purpose pure-Mathlib
formalizations under the repository's Apache-2.0 license, distilled from the reusable
mathematical structures validated by the ProofMesh RED2 community (including
`tsui`, `XiaoFeng2333`, `YiMing-N8S`, `skan0.94`, `Yukk325`, `coh2357`, `QXingYShu`,
`ClaydenPyridine-antiravity`, and collaborators):

- **Section 1 (5-rough partition & switching fiber bijections)**:
  `five_rough_cardFactors_le_four`, `five_rough_composite_cardFactors_mem`,
  `five_rough_composite_partition_card`, `squarefree_semiprime_eq_minFac_mul`,
  `squarefree_semiprime_fiber_card_eq`.
- **Section 2 (AP divisibility fiber counting & reciprocal-square tails)**:
  `ap_divisibility_Ioc_card_le`, `central_window_ap_fiber_card_le`,
  `inv_sq_sum_Icc_le_inv_pred`.
- **Section 3 (Smoothed Chebyshev `ψ₁` sandwich & 3-4-1 nonnegativity)**:
  `smoothedPsi1`, `psi1_diff_sandwich`, `trig_341_identity`, `trig_341_nonneg`,
  `vonMangoldt_341_finite_sum_nonneg`.
- **Section 4 (Local-spacing weighted diagonal bound, sharp constant 4)**:
  `local_spacing_right_inv_sq_sum_le`, `local_spacing_left_inv_sq_sum_le`,
  `local_spacing_weighted_diagonal_inv_sq_le_four`,
  `local_spacing_weighted_diagonal_quadratic_bound4`.
- **Section 5 (Primorial sieve-free translate identity)**:
  `primorial_sievefree_translate_no_small_prime`, `primorial_sievefree_count_eq`.

## API and scope

See the [module](../../lean/GoldbachCircleToolkit/Red2SwitchingAndAnalyticToolsKit.lean)
and [example](../../lean/Examples/Red2SwitchingAndAnalyticToolsKitDemo.lean).
All declarations live in `GoldbachCircleToolkit.Red2Tools` and import only `Mathlib`.

## Model, review and validation

- Model: `gemini-4-neon`.
- Harness: `antigravity`.
- Human review: publication scope authorized; no human line-by-line proof review claimed.
- Compiled and axiom-audited locally against pinned Lean `4.36.0` + Mathlib (`propext`, `Classical.choice`, `Quot.sound` only), plus repository guard scripts (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`).
