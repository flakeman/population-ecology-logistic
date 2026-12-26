import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Discrete Logistic Population Growth Library

An idiomatic Lean 4 / Mathlib4 formalization of the **discrete Verhulst logistic
population model** over `ℝ`, including maximum sustainable yield (MSY), infinite-horizon
induction, and an overshoot counterexample.

## Main Definitions
* `LogisticParams`: Growth rate `r ∈ (0, 1]` and carrying capacity `K > 0`.
* `PopState`: Valid population certificate `x ∈ [0, K]`.
* `GrowthSummary`: Bundled state, growth increment, and next state.
* `growthTerm`, `step`, `iterate`.

## Main Results
* `step_zero` / `step_at_K`: Fixed points at extinction `0` and carrying capacity `K`.
* `growthTerm_nonneg`: Non-negative growth increment for `x ∈ [0, K]`.
* `growthTerm_max_at_half_K`: Maximum sustainable yield occurs at `x = K / 2`.
* `step_nondecreasing` / `step_le_K`: Single-step monotonicity and upper bound.
* `logistic_iter_bounded`: Infinite-horizon invariance `0 ≤ iterate p x n ≤ K`.
* `logistic_iter_monotone`: Infinite-horizon monotonicity `iterate p x n ≤ iterate p x (n + 1)`.
* `overshoot_counterexample`: Formal counterexample when `r = 3 > 1` causes extinction/overshoot.
* `logistic_monotone_bounded_e2e`: End-to-end theorem combining fixed point, MSY, monotonicity, and boundedness.
-/

namespace PopulationEcology

/-- Discrete logistic growth parameters over `ℝ`. -/
structure LogisticParams where
  /-- Intrinsic growth rate in `(0, 1]`. -/
  r : ℝ
  /-- Carrying capacity (`K > 0`). -/
  K : ℝ
  hr_pos : 0 < r
  hr_le : r ≤ 1
  hK : 0 < K

/-- Valid population state certificate `x ∈ [0, K]`. -/
structure PopState (p : LogisticParams) where
  x : ℝ
  hlo : 0 ≤ x
  hhi : x ≤ p.K

/-- Summary bundle for one growth step. -/
structure GrowthSummary where
  current : ℝ
  delta : ℝ
  next : ℝ

/-- Logistic growth increment `Δx = r * x * (1 - x / K)`. -/
noncomputable def growthTerm (p : LogisticParams) (x : ℝ) : ℝ :=
  p.r * x * (1 - x / p.K)

/-- One-step discrete logistic map: `x' = x + r * x * (1 - x / K)`. -/
noncomputable def step (p : LogisticParams) (x : ℝ) : ℝ :=
  x + growthTerm p x

/-- `n`-step iteration of the discrete logistic map. -/
noncomputable def iterate (p : LogisticParams) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | n + 1 => step p (iterate p x0 n)

/-! ### Fixed Points & Maximum Sustainable Yield -/

/-- Extinction `x = 0` is a fixed point. -/
theorem step_zero (p : LogisticParams) : step p 0 = 0 := by
  simp [step, growthTerm]

/-- Carrying capacity `x = K` is a fixed point. -/
theorem step_at_K (p : LogisticParams) : step p p.K = p.K := by
  dsimp only [step, growthTerm]
  field_simp [ne_of_gt p.hK]
  ring

/-- Growth increment is non-negative on `[0, K]`. -/
theorem growthTerm_nonneg (p : LogisticParams) (x : ℝ) (hlo : 0 ≤ x) (hhi : x ≤ p.K) :
    0 ≤ growthTerm p x := by
  have hfac : 0 ≤ 1 - x / p.K := by
    have : x / p.K ≤ 1 := (div_le_one p.hK).mpr hhi
    linarith
  exact mul_nonneg (mul_nonneg (le_of_lt p.hr_pos) hlo) hfac

/-- **Maximum Sustainable Yield (MSY)**: the growth increment achieves its global
maximum at `x = K / 2`, equal to `r * K / 4`. -/
theorem growthTerm_max_at_half_K (p : LogisticParams) (x : ℝ) :
    growthTerm p x ≤ growthTerm p (p.K / 2) ∧ growthTerm p (p.K / 2) = p.r * p.K / 4 := by
  have hval : growthTerm p (p.K / 2) = p.r * p.K / 4 := by
    dsimp only [growthTerm]
    field_simp [ne_of_gt p.hK]
    ring
  refine ⟨?_, hval⟩
  rw [hval]
  have hdiff : p.r * p.K / 4 - growthTerm p x = p.r / p.K * ((x - p.K / 2) * (x - p.K / 2)) := by
    dsimp only [growthTerm]
    field_simp [ne_of_gt p.hK]
    ring
  have hnn : 0 ≤ p.r / p.K * ((x - p.K / 2) * (x - p.K / 2)) :=
    mul_nonneg (div_nonneg (le_of_lt p.hr_pos) (le_of_lt p.hK)) (mul_self_nonneg _)
  linarith

/-! ### Single-Step & Infinite-Horizon Invariance -/

/-- Population never decreases on `[0, K]`. -/
theorem step_nondecreasing (p : LogisticParams) (x : ℝ) (hlo : 0 ≤ x) (hhi : x ≤ p.K) :
    x ≤ step p x := by
  dsimp only [step]
  linarith [growthTerm_nonneg p x hlo hhi]

/-- Population never exceeds carrying capacity `K` when `0 ≤ x ≤ K` and `r ≤ 1`. -/
theorem step_le_K (p : LogisticParams) (x : ℝ) (hlo : 0 ≤ x) (hhi : x ≤ p.K) :
    step p x ≤ p.K := by
  have hstep_eq : p.K - step p x = (p.K - x) * (1 - p.r * x / p.K) := by
    dsimp only [step, growthTerm]
    field_simp [ne_of_gt p.hK]
    ring
  have hrx_le : p.r * x ≤ p.K := by
    calc
      p.r * x ≤ 1 * x := mul_le_mul_of_nonneg_right p.hr_le hlo
      _ = x := one_mul x
      _ ≤ p.K := hhi
  have hfac : 0 ≤ 1 - p.r * x / p.K := by
    have : p.r * x / p.K ≤ 1 := (div_le_one p.hK).mpr hrx_le
    linarith
  have hdiff : 0 ≤ p.K - step p x := by
    rw [hstep_eq]
    exact mul_nonneg (by linarith) hfac
  linarith

/-- **Infinite-horizon boundedness**: starting from `x₀ ∈ [0, K]`, every iterate
stays inside `[0, K]`. -/
theorem logistic_iter_bounded (p : LogisticParams) (x0 : ℝ) (hlo : 0 ≤ x0) (hhi : x0 ≤ p.K) :
    ∀ n : ℕ, 0 ≤ iterate p x0 n ∧ iterate p x0 n ≤ p.K
  | 0 => ⟨hlo, hhi⟩
  | n + 1 => by
      have ⟨hn_lo, hn_hi⟩ := logistic_iter_bounded p x0 hlo hhi n
      exact ⟨le_trans hn_lo (step_nondecreasing p _ hn_lo hn_hi),
             step_le_K p _ hn_lo hn_hi⟩

/-- **Infinite-horizon monotonicity**: starting from `x₀ ∈ [0, K]`, the sequence
is non-decreasing at every step `n : ℕ`. -/
theorem logistic_iter_monotone (p : LogisticParams) (x0 : ℝ) (hlo : 0 ≤ x0) (hhi : x0 ≤ p.K)
    (n : ℕ) : iterate p x0 n ≤ iterate p x0 (n + 1) := by
  have ⟨hn_lo, hn_hi⟩ := logistic_iter_bounded p x0 hlo hhi n
  exact step_nondecreasing p _ hn_lo hn_hi

/-- **Counterexample for `r > 2`**: excessive growth rate causes a state in `(0, K)`
to overshoot above `K` on the very next step. -/
theorem overshoot_counterexample :
    ∃ (r K x : ℝ), 0 < r ∧ 0 < K ∧ 0 < x ∧ x < K ∧ K < x + r * x * (1 - x / K) := by
  refine ⟨3, 10, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### End-to-End Theorem -/

/-- **End-to-end discrete logistic growth theorem**:
combines fixed point at `K`, maximum sustainable yield at `K / 2`, single-step
monotonicity, and boundedness within `[0, K]`. -/
theorem logistic_monotone_bounded_e2e (p : LogisticParams) (st : PopState p) :
    st.x ≤ step p st.x ∧
    step p st.x ≤ p.K ∧
    step p p.K = p.K ∧
    growthTerm p st.x ≤ p.r * p.K / 4 := by
  have ⟨hmsy, hval⟩ := growthTerm_max_at_half_K p st.x
  rw [hval] at hmsy
  exact ⟨step_nondecreasing p st.x st.hlo st.hhi,
         step_le_K p st.x st.hlo st.hhi,
         step_at_K p,
         hmsy⟩

#print axioms logistic_monotone_bounded_e2e
#print axioms logistic_iter_bounded
#print axioms growthTerm_max_at_half_K
#print axioms overshoot_counterexample

end PopulationEcology
