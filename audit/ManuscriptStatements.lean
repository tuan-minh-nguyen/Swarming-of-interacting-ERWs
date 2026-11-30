import Swarm
import SwarmDiameter

open Filter MeasureTheory
open Swarming.Uniform SwarmRestart
open Swarming.Diameter
open scoped Topology

namespace ManuscriptStatements

-- Theorem 1.1: the lower bound is chosen before N.
theorem common_speed (p : ℝ) (m : ℕ) (hp₀ : 1 / 2 < p)
    (hp₁ : p < 1) (hm : 2 ≤ m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 2 ≤ N → ∃ v : ℝ,
      κ ≤ v ∧ v ≤ 2 * p - 1 ∧
      ∀ᵐ U ∂arrayMeasure N, ∀ i : Fin N,
        Tendsto (fun n : ℕ =>
          ((Swarming.Trajectory.trajectory p m U n).pos i : ℝ) / (n : ℝ))
          atTop (nhds v) :=
  M4Blk.main_claim p m hp₀ hp₁ hm

-- Proposition ball: the uniform lower bound also bounds the liminf and limsup.
-- The common-speed theorem is checked above; no separate claim about
-- the manuscript's proof of this intermediate proposition is made.

-- Propositions tight and max-linear-block, with the failure event expanded.
theorem cubic_block (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (_hmN : N ≤ m)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    ∃ B T C₀ L₀ : ℕ, 1 ≤ B ∧ 1 ≤ T ∧ 1 ≤ C₀ ∧ 1 ≤ L₀ ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L ≥ L₀, ∀ r ≥ C₀ * L,
        (arrayMeasure N).real {U |
          pathDiameter (recordTime (posPath p m U) r).toNat (posPath p m U) ≤ (L : ℝ) ∧
          (((T * L : ℕ) : ℕ∞) < recordTime (posPath p m U) (r + B * L) -
            recordTime (posPath p m U) r ∨
            (L : ℝ) / 2 < pathDiameter
              (recordTime (posPath p m U) (r + B * L)).toNat (posPath p m U))}
          ≤ C * Real.exp (-c * (L : ℝ) ^ (1 / 3 : ℝ)) := by
  simpa only [recordBlockFailure] using
    (record_cubic_block_failure_le (N := N) hp₀ hp₁ hm hN)

theorem linear_block (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hm : 2 ≤ m) (hmN : m < N) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    ∃ B T C₀ L₀ : ℕ, 1 ≤ B ∧ 1 ≤ T ∧ 1 ≤ C₀ ∧ 1 ≤ L₀ ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L ≥ L₀, ∀ r ≥ C₀ * L,
        (arrayMeasure N).real {U |
          pathDiameter (recordTime (posPath p m U) r).toNat (posPath p m U) ≤ (L : ℝ) ∧
          (((T * L : ℕ) : ℕ∞) < recordTime (posPath p m U) (r + B * L) -
            recordTime (posPath p m U) r ∨
            (L : ℝ) / 2 < pathDiameter
              (recordTime (posPath p m U) (r + B * L)).toNat (posPath p m U))}
          ≤ C * Real.exp (-c * (L : ℝ)) := by
  simpa only [recordBlockFailure] using
    (record_linear_block_failure_le (N := N) hp₀ hp₁ hm hmN)

-- Proposition max-two-local: an explicit positive prefactor and threshold.
theorem two_walker_block (p : ℝ) (m : ℕ) (hp₀ : 1 / 2 < p)
    (hp₁ : p < 1) (hm : 2 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ r ≥ 10 * L,
        (arrayMeasure 2).real {U |
          pathDiameter (recordTime (posPath p m U) r).toNat (posPath p m U) ≤ 2 * (L : ℝ) ∧
          (L : ℝ) < pathDiameter (recordTime (posPath p m U) (r + L)).toNat (posPath p m U) ∧
          recordTime (posPath p m U) (r + L) - recordTime (posPath p m U) r ≤ ((L ^ 3 : ℕ) : ℕ∞)}
          ≤ C * Real.exp (-c * Real.sqrt (L : ℝ)) := by
  obtain ⟨c, hc, h⟩ := record_two_walker_halving_failure_le_sqrt hp₀ hp₁ hm
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp h
  refine ⟨c, 1, hc, zero_lt_one, max 1 L₀, le_max_left _ _, ?_⟩
  intro L hL r hr
  simpa only [one_mul] using hL₀ L (le_trans (le_max_right _ _) hL) r hr

end ManuscriptStatements

#print axioms ManuscriptStatements.common_speed
#print axioms ManuscriptStatements.cubic_block
#print axioms ManuscriptStatements.linear_block
#print axioms ManuscriptStatements.two_walker_block
