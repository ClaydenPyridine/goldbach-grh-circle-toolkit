import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RecentGoldbachSieveMomentsKit

Independent pure-Mathlib Lean 4.36.0 formalization of five reusable analytic and
combinatorial number-theory bridge layers distilled from uncollected Oct–Dec 2026
arXiv `math.NT` preprints:

1. **Li–Liu / Guo–Li–Luo–Shen–Yan `(1 + α)` Goldbach–Chen framework** (`arXiv:2612.04463`):
   monotonicity in `α`, inclusion of binary Goldbach for all `α ≥ 1`, automatic `α = 2`
   coverage from unordered semiprimes, exact exponent conversion from balanced semiprime
   bounds `r ≤ (N - p)^((α - 1) / α)`, and finite-plus-asymptotic all-range gluing.
2. **Li–Liu fourth-moment (`L⁴`) exceptional-set transfer** (`arXiv:2610.26756`):
   fourth-moment Markov bounds for half-main-term and zero-representation exceptional sets,
   Cauchy–Schwarz bridge from `L²` to `L⁴`, and unified dual sum/difference exceptional-set
   counting from a shared minor-arc fourth-moment budget.
3. **Althöfer–Chen–Perelli–Pintz polynomial-value Goldbach exponents** (`arXiv:2611.09386`):
   exact degree-dependent exponent law `polyGoldbachExp k` (`1/2, 5/8, 3/4, 1 - 1/(k+1)`),
   strict monotonicity, `1/2 ≤ polyGoldbachExp k < 1` for all `k ≥ 2`, and injective
   polynomial-subsequence `L²` exceptional-index transfer.
4. **Leonetti inverse Goldbach sumset and symmetric-difference bounds** (`arXiv:2610.15758`):
   finite `2`-fold and `k`-fold sumset cardinality bounds, quantitative duality converting an
   upper sieve bound on `A` into a lower bound on `B`, and symmetric-difference lower bounds
   forced by sumset density defects.
5. **Matomäki–Pandey–Pliego–Teräväinen–Wang short-interval piecewise-linear positivity**
   (`arXiv:2610.09567`): exact short-interval exponent hierarchy
   (`1/2 < 19/35 < 11/20 < 3/5 < 5/8 < 1`), finite-endpoint positivity reduction for minima
   of affine branches on `[u, v]`, and short-interval model-approximation cancellation transfer.

All definitions and proofs are written independently under Apache-2.0 using only targeted
Mathlib imports and the standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace GoldbachCircleToolkit.RecentGoldbachSieveMoments

open scoped BigOperators

/-! ## Section 1: Li–Liu / Guo–Li–Luo–Shen–Yan `(1 + α)` Goldbach–Chen Framework (`arXiv:2612.04463`) -/

/-- An integer `N` satisfies the Li–Liu `(1 + α)` representation if `N = p + r * q` with `p, q`
prime, `r = 1` or `r` prime, and `(r : ℝ) ≤ (q : ℝ) ^ (α - 1)`. -/
def SatisfiesOnePlusAlpha (α : ℝ) (N : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
    (r : ℝ) ≤ (q : ℝ) ^ (α - 1) ∧ N = p + r * q

/-- Any binary Goldbach representation `N = p + q` satisfies `1 + α` for every `α ≥ 1`. -/
theorem satisfiesOnePlusAlpha_of_goldbach {α : ℝ} (hα : 1 ≤ α) {N p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hN : N = p + q) :
    SatisfiesOnePlusAlpha α N := by
  refine ⟨p, q, 1, hp, hq, Or.inl rfl, ?_, ?_⟩
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
    have hpow : (1 : ℝ) ≤ (q : ℝ) ^ (α - 1) := Real.one_le_rpow hq1 (by linarith)
    simpa using hpow
  · simpa using hN

/-- Monotonicity of `SatisfiesOnePlusAlpha` in the exponent `α`. -/
theorem satisfiesOnePlusAlpha_mono {α β : ℝ} (hαβ : α ≤ β) {N : ℕ}
    (h : SatisfiesOnePlusAlpha α N) :
    SatisfiesOnePlusAlpha β N := by
  rcases h with ⟨p, q, r, hp, hq, hr, hbound, hN⟩
  refine ⟨p, q, r, hp, hq, hr, ?_, hN⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
  exact hbound.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))

/-- Every Chen `1 + 2` representation `N = p + r * q` (with `r = 1` or `r` prime) automatically
satisfies `1 + 2` in the Li–Liu sense by ordering the two prime factors when `r` is prime. -/
theorem satisfiesOnePlusAlpha_two_of_semiprime {N p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r = 1 ∨ r.Prime) (hN : N = p + r * q) :
    SatisfiesOnePlusAlpha 2 N := by
  rcases hr with rfl | hrp
  · exact satisfiesOnePlusAlpha_of_goldbach (by norm_num) hp hq (by simpa using hN)
  · by_cases hle : r ≤ q
    · refine ⟨p, q, r, hp, hq, Or.inr hrp, ?_, hN⟩
      have hsub : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hsub, Real.rpow_one]
      exact_mod_cast hle
    · refine ⟨p, r, q, hp, hrp, Or.inr hq, ?_, ?_⟩
      · have hsub : (2 : ℝ) - 1 = 1 := by norm_num
        rw [hsub, Real.rpow_one]
        exact_mod_cast Nat.le_of_not_ge hle
      · simpa [Nat.mul_comm] using hN

/-- Exponent-conversion bridge for weighted sieves: if `N = p + r * q` with `p, q, r` prime,
`α > 1`, and the smaller factor obeys `(r : ℝ) ≤ (r * q : ℝ) ^ ((α - 1) / α)`, then
`N` satisfies `SatisfiesOnePlusAlpha α N`. -/
theorem satisfiesOnePlusAlpha_of_factor_power_bound {α : ℝ} (hα : 1 < α) {N p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hN : N = p + r * q)
    (hfactor : (r : ℝ) ≤ ((r * q : ℕ) : ℝ) ^ ((α - 1) / α)) :
    SatisfiesOnePlusAlpha α N := by
  refine ⟨p, q, r, hp, hq, Or.inr hr, ?_, hN⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hα_pos : (0 : ℝ) < α := by linarith
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hpow_le : (r : ℝ) ^ α ≤ (((r * q : ℕ) : ℝ) ^ ((α - 1) / α)) ^ α :=
    Real.rpow_le_rpow hr_pos.le hfactor hα_pos.le
  rw [← Real.rpow_mul (by positivity)] at hpow_le
  have hcancel : (α - 1) / α * α = α - 1 := by field_simp [hα_ne]
  rw [hcancel, Nat.cast_mul, Real.mul_rpow hr_pos.le hq_pos.le] at hpow_le
  have hsplit : (r : ℝ) ^ α = (r : ℝ) ^ (α - 1) * (r : ℝ) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring]
    rw [Real.rpow_add hr_pos, Real.rpow_one]
  rw [hsplit] at hpow_le
  have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hr_pos (α - 1)
  exact le_of_mul_le_mul_left hpow_le hrpow_pos

/-- Global all-range gluing bridge (`arXiv:2612.04463`): combining finite-range coverage up to
`N₀` with exponent `α₁` and asymptotic coverage above `N₀` with exponent `α₂` gives uniform
coverage with exponent `max α₁ α₂` for every even `N ≥ 4`. -/
theorem satisfiesOnePlusAlpha_uniform_of_split {α₁ α₂ : ℝ} {N₀ : ℕ}
    (hfin : ∀ N : ℕ, 4 ≤ N → N ≤ N₀ → Even N → SatisfiesOnePlusAlpha α₁ N)
    (hasym : ∀ N : ℕ, N₀ < N → Even N → SatisfiesOnePlusAlpha α₂ N) :
    ∀ N : ℕ, 4 ≤ N → Even N → SatisfiesOnePlusAlpha (max α₁ α₂) N := by
  intro N h4 hev
  by_cases hle : N ≤ N₀
  · exact satisfiesOnePlusAlpha_mono (le_max_left α₁ α₂) (hfin N h4 hle hev)
  · exact satisfiesOnePlusAlpha_mono (le_max_right α₁ α₂) (hasym N (Nat.lt_of_not_ge hle) hev)

/-! ## Section 2: Li–Liu Fourth-Moment (`L⁴`) Exceptional-Set Transfer (`arXiv:2610.26756`) -/

/-- Fourth-moment exceptional-set cardinality bound: on any subset `B ⊆ E` where the main term
satisfies `c ≤ M n` (`c > 0`) and `R n ≤ M n / 2`, the cardinality of `B` is bounded by
`16 * (∑ n ∈ E, (R n - M n)^4) / c^4`. -/
theorem exceptional_set_l4_half_card_le {ι : Type*} [DecidableEq ι]
    (E B : Finset ι) (R M : ι → ℝ) (c : ℝ)
    (hBE : B ⊆ E) (hc : 0 < c)
    (hM : ∀ n ∈ B, c ≤ M n)
    (hfail : ∀ n ∈ B, R n ≤ M n / 2) :
    (B.card : ℝ) * (c / 2) ^ 4 ≤ ∑ n ∈ E, (R n - M n) ^ 4 := by
  have hstep : ∀ n ∈ B, (c / 2) ^ 4 ≤ (R n - M n) ^ 4 := by
    intro n hn
    have hMn : c ≤ M n := hM n hn
    have hRn : R n ≤ M n / 2 := hfail n hn
    have hgap : c / 2 ≤ M n - R n := by linarith
    have hsq1 : (c / 2) ^ 2 ≤ (M n - R n) ^ 2 := by nlinarith
    have hsq2 : ((c / 2) ^ 2) ^ 2 ≤ ((M n - R n) ^ 2) ^ 2 := by nlinarith
    calc
      (c / 2) ^ 4 = ((c / 2) ^ 2) ^ 2 := by ring
      _ ≤ ((M n - R n) ^ 2) ^ 2 := hsq2
      _ = (R n - M n) ^ 4 := by ring
  calc
    (B.card : ℝ) * (c / 2) ^ 4 = ∑ _n ∈ B, (c / 2) ^ 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, (R n - M n) ^ 4 := Finset.sum_le_sum hstep
    _ ≤ ∑ n ∈ E, (R n - M n) ^ 4 := Finset.sum_le_sum_of_subset_of_nonneg hBE
      (fun n _ _ => by positivity)

/-- Zero-representation fourth-moment exceptional-set bound: if `R n = 0` and `c ≤ M n` (`c > 0`)
on `B ⊆ E`, then `(B.card : ℝ) * c ^ 4 ≤ ∑ n ∈ E, (R n - M n) ^ 4`. -/
theorem exceptional_set_l4_zero_card_le {ι : Type*} [DecidableEq ι]
    (E B : Finset ι) (R M : ι → ℝ) (c : ℝ)
    (hBE : B ⊆ E) (hc : 0 < c)
    (hM : ∀ n ∈ B, c ≤ M n)
    (hzero : ∀ n ∈ B, R n = 0) :
    (B.card : ℝ) * c ^ 4 ≤ ∑ n ∈ E, (R n - M n) ^ 4 := by
  have hstep : ∀ n ∈ B, c ^ 4 ≤ (R n - M n) ^ 4 := by
    intro n hn
    have hMn : c ≤ M n := hM n hn
    have h4eq : (R n - M n) ^ 4 = ((M n) ^ 2) ^ 2 := by
      rw [hzero n hn]
      ring
    have hsq : c ^ 2 ≤ (M n) ^ 2 := by nlinarith
    have h4 : (c ^ 2) ^ 2 ≤ ((M n) ^ 2) ^ 2 := by nlinarith
    linarith [show c ^ 4 = (c ^ 2) ^ 2 by ring, h4eq]
  calc
    (B.card : ℝ) * c ^ 4 = ∑ _n ∈ B, c ^ 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, (R n - M n) ^ 4 := Finset.sum_le_sum hstep
    _ ≤ ∑ n ∈ E, (R n - M n) ^ 4 := Finset.sum_le_sum_of_subset_of_nonneg hBE
      (fun n _ _ => by positivity)

/-- Finite Cauchy–Schwarz bridge linking `L²` and `L⁴` moments on any finite index set `S`:
`(∑ k ∈ S, (f k)^2)^2 ≤ S.card * ∑ k ∈ S, (f k)^4`. -/
theorem sq_l2_moment_le_card_mul_l4_moment {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ k ∈ S, (f k) ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, (f k) ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun k => (f k) ^ 2)
  have h1 : ∑ k ∈ S, (1 : ℝ) * (f k) ^ 2 = ∑ k ∈ S, (f k) ^ 2 := by simp
  have h2 : ∑ _k ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
  have h3 : ∑ k ∈ S, ((f k) ^ 2) ^ 2 = ∑ k ∈ S, (f k) ^ 4 :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [h1, h2, h3] at h
  exact h

/-- Dual sum-and-difference exceptional-set transfer (`arXiv:2610.26756`): when both Goldbach sums
`R₊` and prime differences `R₋` share a common fourth-moment minor-arc bound `B₄`, the combined
exceptional count `|B₊| + |B₋|` satisfies `(|B₊| + |B₋|) * c⁴ ≤ 2 * B₄`. -/
theorem dual_sum_diff_l4_exceptional_card_le {ι : Type*} [DecidableEq ι]
    (E Bplus Bminus : Finset ι) (Rplus Mplus Rminus Mminus : ι → ℝ) (c B4 : ℝ)
    (hBp : Bplus ⊆ E) (hBm : Bminus ⊆ E) (hc : 0 < c)
    (hMp : ∀ n ∈ Bplus, c ≤ Mplus n) (hZp : ∀ n ∈ Bplus, Rplus n = 0)
    (hMm : ∀ n ∈ Bminus, c ≤ Mminus n) (hZm : ∀ n ∈ Bminus, Rminus n = 0)
    (hB4p : ∑ n ∈ E, (Rplus n - Mplus n) ^ 4 ≤ B4)
    (hB4m : ∑ n ∈ E, (Rminus n - Mminus n) ^ 4 ≤ B4) :
    ((Bplus.card : ℝ) + (Bminus.card : ℝ)) * c ^ 4 ≤ 2 * B4 := by
  have hp := (exceptional_set_l4_zero_card_le E Bplus Rplus Mplus c hBp hc hMp hZp).trans hB4p
  have hm := (exceptional_set_l4_zero_card_le E Bminus Rminus Mminus c hBm hc hMm hZm).trans hB4m
  linarith

/-! ## Section 3: Althöfer–Chen–Perelli–Pintz Polynomial Goldbach Exponents (`arXiv:2611.09386`) -/

/-- The degree-dependent exceptional-set exponent `α_k` from Althöfer–Chen–Perelli–Pintz
(`arXiv:2611.09386`) for binary Goldbach representations among values `2 * φ(n)` of a degree-`k`
polynomial (`k ≥ 2`): `1/2` for `k = 2`, `5/8` for `k = 3`, `3/4` for `k = 4`, and
`1 - 1 / (k + 1)` for `k > 4`. -/
noncomputable def polyGoldbachExp (k : ℕ) : ℝ :=
  if k = 2 then 1 / 2
  else if k = 3 then 5 / 8
  else if k = 4 then 3 / 4
  else 1 - 1 / ((k : ℝ) + 1)

theorem polyGoldbachExp_two : polyGoldbachExp 2 = 1 / 2 := by
  simp [polyGoldbachExp]

theorem polyGoldbachExp_three : polyGoldbachExp 3 = 5 / 8 := by
  simp [polyGoldbachExp]

theorem polyGoldbachExp_four : polyGoldbachExp 4 = 3 / 4 := by
  simp [polyGoldbachExp]

theorem polyGoldbachExp_ge_five {k : ℕ} (hk : 5 ≤ k) :
    polyGoldbachExp k = 1 - 1 / ((k : ℝ) + 1) := by
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  have h4 : k ≠ 4 := by omega
  simp [polyGoldbachExp, h2, h3, h4]

/-- For every polynomial degree `k ≥ 2`, `polyGoldbachExp k` is strictly less than `1`, ensuring
a power-saving exceptional set `N^(α_k + o(1))`. -/
theorem polyGoldbachExp_lt_one {k : ℕ} (hk : 2 ≤ k) : polyGoldbachExp k < 1 := by
  by_cases h2 : k = 2
  · subst h2; rw [polyGoldbachExp_two]; norm_num
  · by_cases h3 : k = 3
    · subst h3; rw [polyGoldbachExp_three]; norm_num
    · by_cases h4 : k = 4
      · subst h4; rw [polyGoldbachExp_four]; norm_num
      · have h5 : 5 ≤ k := by omega
        rw [polyGoldbachExp_ge_five h5]
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hdiv : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hpos
        linarith

/-- For every polynomial degree `k ≥ 2`, `1 / 2 ≤ polyGoldbachExp k`. -/
theorem polyGoldbachExp_ge_half {k : ℕ} (hk : 2 ≤ k) : (1 / 2 : ℝ) ≤ polyGoldbachExp k := by
  by_cases h2 : k = 2
  · subst h2; rw [polyGoldbachExp_two]
  · by_cases h3 : k = 3
    · subst h3; rw [polyGoldbachExp_three]; norm_num
    · by_cases h4 : k = 4
      · subst h4; rw [polyGoldbachExp_four]; norm_num
      · have h5 : 5 ≤ k := by omega
        rw [polyGoldbachExp_ge_five h5]
        have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h5
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hle : 1 / ((k : ℝ) + 1) ≤ 1 / 2 := by
          rw [one_div_le_one_div hpos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith

/-- Strict monotonicity of `polyGoldbachExp` on degrees `k ≥ 2`. -/
theorem polyGoldbachExp_strictMono {j k : ℕ} (hj : 2 ≤ j) (hjk : j < k) :
    polyGoldbachExp j < polyGoldbachExp k := by
  by_cases hj2 : j = 2
  · subst hj2
    by_cases hk3 : k = 3
    · subst hk3; rw [polyGoldbachExp_two, polyGoldbachExp_three]; norm_num
    · by_cases hk4 : k = 4
      · subst hk4; rw [polyGoldbachExp_two, polyGoldbachExp_four]; norm_num
      · have hk5 : 5 ≤ k := by omega
        rw [polyGoldbachExp_two, polyGoldbachExp_ge_five hk5]
        have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hlt : 1 / ((k : ℝ) + 1) < 1 / 2 := by
          rw [one_div_lt_one_div hpos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
  · by_cases hj3 : j = 3
    · subst hj3
      by_cases hk4 : k = 4
      · subst hk4; rw [polyGoldbachExp_three, polyGoldbachExp_four]; norm_num
      · have hk5 : 5 ≤ k := by omega
        rw [polyGoldbachExp_three, polyGoldbachExp_ge_five hk5]
        have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hlt : 1 / ((k : ℝ) + 1) < 3 / 8 := by
          rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
          linarith
        linarith
    · by_cases hj4 : j = 4
      · subst hj4
        have hk5 : 5 ≤ k := by omega
        rw [polyGoldbachExp_four, polyGoldbachExp_ge_five hk5]
        have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hlt : 1 / ((k : ℝ) + 1) < 1 / 4 := by
          rw [one_div_lt_one_div hpos (by norm_num : (0 : ℝ) < 4)]
          linarith
        linarith
      · have hj5 : 5 ≤ j := by omega
        have hk5 : 5 ≤ k := by omega
        rw [polyGoldbachExp_ge_five hj5, polyGoldbachExp_ge_five hk5]
        have hltR : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
        have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hdiv : 1 / ((k : ℝ) + 1) < 1 / ((j : ℝ) + 1) := by
          rw [one_div_lt_one_div hkpos hjpos]
          linarith
        linarith

/-- Sparse polynomial-subsequence `L²` exceptional-index transfer (`arXiv:2611.09386`): if `φ`
is injective on `I` and `B ⊆ I` consists of indices where `R (φ n) = 0` while `c ≤ M (φ n)`,
then `(B.card : ℝ) * c ^ 2 ≤ ∑ m ∈ I.image φ, (R m - M m) ^ 2`. -/
theorem sparse_poly_exceptional_card_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I B : Finset ι) (φ : ι → κ) (R M : κ → ℝ) (c : ℝ)
    (hBI : B ⊆ I) (hinj : Set.InjOn φ (I : Set ι)) (hc : 0 < c)
    (hM : ∀ n ∈ B, c ≤ M (φ n))
    (hzero : ∀ n ∈ B, R (φ n) = 0) :
    (B.card : ℝ) * c ^ 2 ≤ ∑ m ∈ I.image φ, (R m - M m) ^ 2 := by
  have hsub : B.image φ ⊆ I.image φ := Finset.image_subset_image hBI
  have hinjB : Set.InjOn φ (B : Set ι) := hinj.mono (by exact_mod_cast hBI)
  have hcard : (B.image φ).card = B.card := Finset.card_image_of_injOn hinjB
  have hstep : ∀ m ∈ B.image φ, c ^ 2 ≤ (R m - M m) ^ 2 := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    have hMn : c ≤ M (φ n) := hM n hn
    rw [hzero n hn, zero_sub, neg_sq]
    nlinarith
  calc
    (B.card : ℝ) * c ^ 2 = ((B.image φ).card : ℝ) * c ^ 2 := by rw [hcard]
    _ = ∑ _m ∈ B.image φ, c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ B.image φ, (R m - M m) ^ 2 := Finset.sum_le_sum hstep
    _ ≤ ∑ m ∈ I.image φ, (R m - M m) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)

/-! ## Section 4: Leonetti Inverse Goldbach Sumset & Symmetric-Difference Bounds (`arXiv:2610.15758`) -/

/-- Truncated finite `2`-fold sumset `((A + B) ∩ [0, x])`. -/
def sumsetTrunc (A B : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.image₂ (· + ·) A B).filter (· ≤ x)

/-- Cardinality of `(A + B) ∩ [0, x]` is at most `|A ∩ [0, x]| * |B ∩ [0, x]|`. -/
theorem card_sumsetTrunc_le_mul (A B : Finset ℕ) (x : ℕ) :
    (sumsetTrunc A B x).card ≤ (A.filter (· ≤ x)).card * (B.filter (· ≤ x)).card := by
  have hsub : sumsetTrunc A B x ⊆ Finset.image₂ (· + ·) (A.filter (· ≤ x)) (B.filter (· ≤ x)) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨himg, hsx⟩
    rcases Finset.mem_image₂.mp himg with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_trans (Nat.le_add_right a b) hsx⟩,
      b, Finset.mem_filter.mpr ⟨hb, le_trans (Nat.le_add_left b a) hsx⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image₂_le _ _ _)

/-- Finite `k`-fold Minkowski sumset of a list of finite subsets of `ℕ`. -/
def kFoldSumset : List (Finset ℕ) → Finset ℕ
  | [] => {0}
  | A :: rest => Finset.image₂ (· + ·) A (kFoldSumset rest)

/-- General `k`-fold truncated sumset bound:
`|(A₁ + ⋯ + Aₖ) ∩ [0, x]| ≤ ∏ᵢ |Aᵢ ∩ [0, x]|`. -/
theorem card_kFoldSumset_filter_le_prod (L : List (Finset ℕ)) (x : ℕ) :
    ((kFoldSumset L).filter (· ≤ x)).card ≤ (L.map (fun A => (A.filter (· ≤ x)).card)).prod := by
  induction L with
  | nil =>
    simp [kFoldSumset]
    exact (Finset.card_filter_le ({0} : Finset ℕ) (· ≤ x)).trans (by simp)
  | cons A rest ih =>
    have hsub : ((kFoldSumset (A :: rest)).filter (· ≤ x)) ⊆
        Finset.image₂ (· + ·) (A.filter (· ≤ x)) ((kFoldSumset rest).filter (· ≤ x)) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨himg, hsx⟩
      rcases Finset.mem_image₂.mp himg with ⟨a, ha, b, hb, rfl⟩
      exact Finset.mem_image₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_trans (Nat.le_add_right a b) hsx⟩,
        b, Finset.mem_filter.mpr ⟨hb, le_trans (Nat.le_add_left b a) hsx⟩, rfl⟩
    calc
      ((kFoldSumset (A :: rest)).filter (· ≤ x)).card
          ≤ (Finset.image₂ (· + ·) (A.filter (· ≤ x)) ((kFoldSumset rest).filter (· ≤ x))).card :=
            Finset.card_le_card hsub
      _ ≤ (A.filter (· ≤ x)).card * ((kFoldSumset rest).filter (· ≤ x)).card :=
            Finset.card_image₂_le _ _ _
      _ ≤ (A.filter (· ≤ x)).card * (rest.map (fun B => (B.filter (· ≤ x)).card)).prod :=
            Nat.mul_le_mul_left _ ih
      _ = ((A :: rest).map (fun B => (B.filter (· ≤ x)).card)).prod := by simp

/-- Any target set `P` is covered by a candidate set `S` plus their symmetric difference:
`|P| ≤ |S| + |symmDiff S P|`. -/
theorem card_le_add_card_symmDiff {α : Type*} [DecidableEq α] (S P : Finset α) :
    P.card ≤ S.card + (symmDiff S P).card := by
  have hsub : P ⊆ S ∪ symmDiff S P := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hx, hxS⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le S (symmDiff S P))

/-- Quantitative inverse-Goldbach duality (`arXiv:2610.15758`, Theorem 1): an upper bound
`|A ∩ [0, x]| ≤ U` (`U > 0`) together with small symmetric difference
`|symmDiff (sumsetTrunc A B x) P| ≤ |P| / 2` forces the complementary lower bound
`|P| / (2 * U) ≤ |B ∩ [0, x]|`. -/
theorem inverse_goldbach_lower_from_upper (A B P : Finset ℕ) (x : ℕ) (U : ℝ)
    (hU : 0 < U)
    (hA : ((A.filter (· ≤ x)).card : ℝ) ≤ U)
    (hdiff : ((symmDiff (sumsetTrunc A B x) P).card : ℝ) ≤ (P.card : ℝ) / 2) :
    (P.card : ℝ) / (2 * U) ≤ ((B.filter (· ≤ x)).card : ℝ) := by
  have hcov : (P.card : ℝ) ≤ (sumsetTrunc A B x).card + (symmDiff (sumsetTrunc A B x) P).card := by
    exact_mod_cast card_le_add_card_symmDiff (sumsetTrunc A B x) P
  have hmul : ((sumsetTrunc A B x).card : ℝ) ≤
      ((A.filter (· ≤ x)).card : ℝ) * ((B.filter (· ≤ x)).card : ℝ) := by
    exact_mod_cast card_sumsetTrunc_le_mul A B x
  have hBnonneg : (0 : ℝ) ≤ ((B.filter (· ≤ x)).card : ℝ) := Nat.cast_nonneg _
  have hAB : ((sumsetTrunc A B x).card : ℝ) ≤ U * ((B.filter (· ≤ x)).card : ℝ) :=
    hmul.trans (mul_le_mul_of_nonneg_right hA hBnonneg)
  have hhalf : (P.card : ℝ) / 2 ≤ U * ((B.filter (· ≤ x)).card : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * U)]
  linarith

/-- Symmetric-difference lower bound from a sumset density defect (`arXiv:2610.15758`, Theorem 2):
if `|S| ≤ θ * |P|` then `(1 - θ) * |P| ≤ |symmDiff S P|`. -/
theorem symmDiff_card_ge_of_density_defect {α : Type*} [DecidableEq α]
    (S P : Finset α) (θ : ℝ) (hS : (S.card : ℝ) ≤ θ * (P.card : ℝ)) :
    (1 - θ) * (P.card : ℝ) ≤ ((symmDiff S P).card : ℝ) := by
  have hcov : (P.card : ℝ) ≤ (S.card : ℝ) + ((symmDiff S P).card : ℝ) := by
    exact_mod_cast card_le_add_card_symmDiff S P
  linarith

/-! ## Section 5: Short-Interval Exponent Hierarchy & Piecewise-Linear Positivity (`arXiv:2610.09567`) -/

/-- Exact short-interval exponent hierarchy from Matomäki–Pandey–Pliego–Teräväinen–Wang
(`arXiv:2610.09567`): Möbius cancellation improves `11/20 → 19/35`, and Gowers uniformity
of `Λ - Λ_Cramér` improves `5/8 → 3/5`. -/
theorem short_interval_exponent_hierarchy :
    (1 / 2 : ℝ) < 19 / 35 ∧
    (19 / 35 : ℝ) < 11 / 20 ∧
    (11 / 20 : ℝ) < 3 / 5 ∧
    (3 / 5 : ℝ) < 5 / 8 ∧
    (5 / 8 : ℝ) < 1 := by
  norm_num

/-- Positivity of a single affine function `a * t + b` on `[u, v]` follows from positivity at
the two endpoints `u` and `v`. -/
theorem affine_pos_on_Icc_of_endpoints {a b u v t : ℝ}
    (hu : 0 < a * u + b) (hv : 0 < a * v + b) (hut : u ≤ t) (htv : t ≤ v) :
    0 < a * t + b := by
  by_cases ha : 0 ≤ a
  · nlinarith
  · nlinarith

/-- Finite-endpoint positivity reduction (`arXiv:2610.09567`): the pointwise minimum of a
nonempty finite family of affine functions `aᵢ t + bᵢ` is strictly positive on the entire
closed interval `[u, v]` if and only if every branch is strictly positive at both `u` and `v`. -/
theorem finite_affine_min_pos_on_Icc_iff {ι : Type*} (I : Finset ι)
    (a b : ι → ℝ) {u v : ℝ} (huv : u ≤ v) :
    (∀ t, u ≤ t → t ≤ v → ∀ i ∈ I, 0 < a i * t + b i) ↔
    (∀ i ∈ I, 0 < a i * u + b i ∧ 0 < a i * v + b i) := by
  constructor
  · intro hall i hi
    exact ⟨hall u le_rfl huv i hi, hall v huv le_rfl i hi⟩
  · intro hend t hut htv i hi
    exact affine_pos_on_Icc_of_endpoints (hend i hi).1 (hend i hi).2 hut htv

/-- Short-interval cancellation transfer (`arXiv:2610.09567`): if `f` approximates a model `g`
with average error at most `δ` on a finite interval `I` and `g` itself cancels to within `η`,
then `f` cancels to within `δ + η` on `I`. -/
theorem short_interval_cancellation_of_model_close {ι : Type*}
    (I : Finset ι) (f g : ι → ℝ) (δ η : ℝ)
    (hdiff : |∑ n ∈ I, (f n - g n)| ≤ δ * (I.card : ℝ))
    (hmodel : |∑ n ∈ I, g n| ≤ η * (I.card : ℝ)) :
    |∑ n ∈ I, f n| ≤ (δ + η) * (I.card : ℝ) := by
  have hsplit : ∑ n ∈ I, f n = (∑ n ∈ I, (f n - g n)) + (∑ n ∈ I, g n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsplit]
  calc
    |(∑ n ∈ I, (f n - g n)) + (∑ n ∈ I, g n)|
        ≤ |∑ n ∈ I, (f n - g n)| + |∑ n ∈ I, g n| := abs_add_le _ _
    _ ≤ δ * (I.card : ℝ) + η * (I.card : ℝ) := add_le_add hdiff hmodel
    _ = (δ + η) * (I.card : ℝ) := by ring

end GoldbachCircleToolkit.RecentGoldbachSieveMoments
