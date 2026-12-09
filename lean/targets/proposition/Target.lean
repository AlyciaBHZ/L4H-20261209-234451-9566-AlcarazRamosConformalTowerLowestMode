import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Field

open Filter Topology

noncomputable def AlcarazRamosConformalTower.poly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => AlcarazRamosConformalTower.poly (n + 2) - Polynomial.X * AlcarazRamosConformalTower.poly n

noncomputable def AlcarazRamosConformalTower.P (M : ℕ) : Polynomial ℝ := AlcarazRamosConformalTower.poly (M + 2)

noncomputable def AlcarazRamosConformalTower.quasienergy (M i : ℕ) : ℝ :=
  let roots := ((AlcarazRamosConformalTower.P M).roots.filter (fun z => 0 < z)).sort (· ≥ ·)
  (roots.getD (i - 1) 0) ^ (-(1 / 3 : ℝ))

def wishpool_target_prop : Prop :=
  ∀ i : ℕ, 1 ≤ i →
    Tendsto (fun m : ℕ => ((3 * m : ℕ) : ℝ) * AlcarazRamosConformalTower.quasienergy (3 * m) i) atTop
      (𝓝 (Real.pi * (2 * Real.sqrt 3) * (7 / 6 + (i : ℝ) - 1)))
