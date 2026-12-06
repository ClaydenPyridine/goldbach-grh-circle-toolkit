import GoldbachCircleToolkit.Red2SwitchingAndAnalyticToolsKit

namespace GoldbachCircleToolkit.Red2Tools

/-- End-to-end demo of the exact AP residue bound on the central window. -/
theorem centralWindowApFiberDemo (N d r : ℕ) (hd : 0 < d) :
    ((Finset.range N).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ p % d = r % d)).card ≤
      N / (3 * d) + 1 :=
  central_window_ap_fiber_card_le hd

/-- End-to-end demo of the smoothed Chebyshev `ψ₁` discrete difference sandwich. -/
theorem psi1DiffSandwichDemo {x h : ℝ} (hh : 0 < h) (hhx : h ≤ x) :
    (smoothedPsi1 x - smoothedPsi1 (x - h)) / h ≤ Chebyshev.psi x ∧
    Chebyshev.psi x ≤ (smoothedPsi1 (x + h) - smoothedPsi1 x) / h :=
  psi1_diff_sandwich hh hhx

/-- End-to-end demo of the sharp constant-4 weighted diagonal bound for local-spacing Hilbert energy. -/
theorem localSpacingDiagonalDemo {R : ℕ} {x δ a b : Fin R → ℝ}
    (hx : StrictMono x) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |x r - x s|) :
    ∑ s : Fin R, (a s ^ 2 + b s ^ 2) * (∑ r : Fin R, δ r * (1 / (x r - x s)) ^ 2) ≤
      4 * ∑ s : Fin R, (a s ^ 2 + b s ^ 2) / δ s :=
  local_spacing_weighted_diagonal_quadratic_bound4 hx hδ hsep

end GoldbachCircleToolkit.Red2Tools
