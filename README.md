# Discrete Logistic Population Growth Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25655613.svg)](https://doi.org/10.5281/zenodo.25655613)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of the **discrete Verhulst logistic population model** (`leanprover/lean4:v4.38.0-rc2`), including maximum sustainable yield (MSY), infinite-horizon induction, and a formal overshoot counterexample.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Agriculture & Environment / `Population Ecology`

## Library Overview (`PopulationEcologyLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `LogisticParams`, `PopState`, `GrowthSummary`.

**10 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
1. `step_zero` — fixed point at extinction `0`.
2. `step_at_K` — fixed point at carrying capacity `K`.
3. `growthTerm_nonneg` — non-negative growth increment on `[0, K]`.
4. `growthTerm_max_at_half_K` — maximum sustainable yield occurs at `x = K / 2`, equal to `r * K / 4`.
5. `step_nondecreasing` — single-step monotonicity `x ≤ step p x`.
6. `step_le_K` — single-step upper bound `step p x ≤ K`.
7. `logistic_iter_bounded` — infinite-horizon invariance `∀ n : ℕ, 0 ≤ iterate p x₀ n ≤ K`.
8. `logistic_iter_monotone` — infinite-horizon monotonicity.
9. `overshoot_counterexample` — formal proof that `r = 3` causes overshoot above `K`.
10. **`logistic_monotone_bounded_e2e`** — end-to-end theorem combining fixed point, MSY, monotonicity, and boundedness.

### Verification Status
- `lake env lean PopulationEcologyLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

![Logistic Growth](logistic_growth.png)

## Quick Start
```bash
git clone https://github.com/flakeman/population-ecology-logistic.git
cd population-ecology-logistic
lake env lean PopulationEcologyLibrary.lean
python simulate.py
```

## Citation
```bibtex
@software{kulanov2026_population_ecology_logistic,
  author = {Kulanov, Vladimir},
  title = {Discrete Logistic Population Growth Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25655613},
  url = {https://github.com/flakeman/population-ecology-logistic}
}
```
