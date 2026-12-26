# Discrete Logistic Population Growth in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked formalization of **discrete logistic population growth** `x' = x + r * x * (1 - x / K)` over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`), proving fixed-point invariance at `K`, monotonicity, and boundedness `x ≤ x' ≤ K` for `0 < r ≤ 1`.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Agriculture & Environment / `Population Ecology`

## Verification
- `lake env lean PopulationEcologyModel.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.
- Python Monte Carlo (`10,000` random states): **`0` violations**.

![Logistic Growth](logistic_growth.png)
