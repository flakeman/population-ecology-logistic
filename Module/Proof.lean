import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace PopulationEcology

/-- Discrete logistic growth parameters over `ℝ`. -/
structure LogisticParams where
  r : ℝ          -- intrinsic growth rate in (0, 1]
  K : ℝ          -- carrying capacity > 0
  hr_pos : 0 < r
  hr_le : r ≤ 1
  hK : 0 < K

/-- One-step discrete logistic map: `x' = x + r * x * (1 - x / K)`. -/
noncomputable def step (p : LogisticParams) (x : ℝ) : ℝ :=
  x + p.r * x * (1 - x / p.K)

/-- Carrying capacity `K` is a fixed point. -/
theorem step_at_K (p : LogisticParams) : step p p.K = p.K := by
  dsimp only [step]
  field_simp [ne_of_gt p.hK]
  ring

/-- End-to-end boundedness & monotonicity theorem:
if `0 ≤ x ≤ K`, then `x ≤ step p x ≤ K`. -/
theorem logistic_monotone_bounded_e2e (p : LogisticParams) (x : ℝ)
    (hlo : 0 ≤ x) (hhi : x ≤ p.K) :
    x ≤ step p x ∧ step p x ≤ p.K := by
  have h1 : 0 ≤ 1 - x / p.K := by
    have : x / p.K ≤ 1 := (div_le_one p.hK).mpr hhi
    linarith
  have hgrowth : 0 ≤ p.r * x * (1 - x / p.K) :=
    mul_nonneg (mul_nonneg (le_of_lt p.hr_pos) hlo) h1
  constructor
  · dsimp only [step]
    linarith
  · have hstep_eq : p.K - step p x = (p.K - x) * (1 - p.r * x / p.K) := by
      dsimp only [step]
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

#print axioms logistic_monotone_bounded_e2e

end PopulationEcology
