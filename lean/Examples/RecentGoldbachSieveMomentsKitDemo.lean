import GoldbachCircleToolkit.RecentGoldbachSieveMomentsKit

namespace GoldbachCircleToolkit.RecentGoldbachSieveMoments

/-- End-to-end demo of the Li–Liu `(1 + α)` framework: `4 = 2 + 2` satisfies `1 + 1.699998`. -/
theorem onePlusAlphaFourDemo : SatisfiesOnePlusAlpha (1699998 / 1000000) 4 :=
  satisfiesOnePlusAlpha_of_goldbach (by norm_num) Nat.prime_two Nat.prime_two (by norm_num)

/-- End-to-end demo of the Althöfer–Chen–Perelli–Pintz polynomial exponent law. -/
theorem polyGoldbachExpCubicLtQuarticDemo : polyGoldbachExp 3 < polyGoldbachExp 4 :=
  polyGoldbachExp_strictMono (by norm_num) (by norm_num)

/-- End-to-end demo of the finite-endpoint piecewise-linear positivity reduction on `[0, 1]`. -/
theorem finiteAffinePositivityDemo :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i ∈ ({0, 1} : Finset ℕ),
      0 < (if i = 0 then (1 : ℝ) else -1 / 2) * t + (if i = 0 then (1 / 4 : ℝ) else 1) := by
  refine (finite_affine_min_pos_on_Icc_iff ({0, 1} : Finset ℕ)
    (fun i => if i = 0 then (1 : ℝ) else -1 / 2)
    (fun i => if i = 0 then (1 / 4 : ℝ) else 1) (by norm_num)).mpr ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num

end GoldbachCircleToolkit.RecentGoldbachSieveMoments
