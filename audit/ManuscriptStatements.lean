import Swarm
import SwarmDiameter

open Filter MeasureTheory
open Swarming.Uniform SwarmRestart
open Swarming.Diameter
open scoped Topology BigOperators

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

-- Lemma max-spatial-sums: constants precede the population size.
theorem spatial_sums (p : ℝ) (m q : ℕ) (hp₀ : 1 / 2 < p)
    (hp₁ : p < 1) (hm : 2 ≤ m) (_hq : q = 1 ∨ q = 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (N : ℕ) (i : Fin N) (b L : ℕ) (u : ℝ), 1 ≤ L → 1 ≤ u →
        (arrayMeasure N).real {U | C * L + u <
          ∑ x ∈ Finset.Ico b (b + L),
            SwarmMarks.hof p (SwarmLogRatio.siteMarks p m U i) x ^ q} ≤
          C * ((L : ℝ) + 1) * Real.exp (-c * u ^ (1 / (q + 1 : ℝ))) := by
  obtain ⟨c, C, hc, hC, h⟩ := arrayMeasure_sum_hof_pow_tail hp₀ hp₁ hm q
  exact ⟨c, C, hc, hC, fun N i b L u _ hu =>
    h N i b L u (zero_lt_one.trans_le hu)⟩

-- Proposition ball, as a consequence of the stronger common-speed theorem.
theorem ballistic (p : ℝ) (m : ℕ) (hp₀ : 1 / 2 < p)
    (hp₁ : p < 1) (hm : 2 ≤ m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ᵐ U ∂arrayMeasure N, ∀ i : Fin N,
        κ ≤ liminf (fun n : ℕ =>
          ((Swarming.Trajectory.trajectory p m U n).pos i : ℝ) / (n : ℝ)) atTop := by
  obtain ⟨κ, hκ, h⟩ := common_speed p m hp₀ hp₁ hm
  refine ⟨κ, hκ, ?_⟩
  intro N hN
  obtain ⟨v, hv, _, hae⟩ := h N hN
  filter_upwards [hae] with U hU
  intro i
  rw [(hU i).liminf_eq]
  exact hv

-- Proposition diameter: the pathwise diameter divided by time tends to zero.
theorem sublinear_diameter (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    ∀ᵐ U ∂arrayMeasure N,
      Tendsto (fun n : ℕ => pathDiameter n (posPath p m U) / (n : ℝ))
        atTop (nhds 0) := by
  simpa only [pathDiameter, posPath, DiamAssembly.XA, SepGroup.Model.X] using
    (DiamAssemblyHcomp.diam_actual (N := N) hp₀ hp₁ hm hN)

-- First assertion of Proposition transience.
theorem transience_to_right (N m : ℕ) (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (i : Fin N) :
    ∀ᵐ U ∂arrayMeasure N,
      Tendsto (fun n => (Swarming.Trajectory.trajectory p m U n).pos i) atTop atTop := by
  obtain ⟨j, hj⟩ := DiamAssembly.exists_ne_fin hN i
  exact SwarmBad.ae_transience_actual hp₀ hp₁ hm i j (fun h => hj h.symm)

-- Uniform tightness assertion of Lemma record-tightness.
theorem record_uniform_tightness (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ r : ℕ, (arrayMeasure N).real
      {U | (K : ℝ) < pathDiameter (recordTime (posPath p m U) r).toNat
        (posPath p m U)} ≤ ε :=
  record_diameter_tight hp₀ hp₁ hm hN hε

end ManuscriptStatements

#print axioms ManuscriptStatements.common_speed
#print axioms ManuscriptStatements.cubic_block
#print axioms ManuscriptStatements.linear_block
#print axioms ManuscriptStatements.two_walker_block

#print axioms ManuscriptStatements.spatial_sums
#print axioms ManuscriptStatements.ballistic

#print axioms ManuscriptStatements.sublinear_diameter
#print axioms ManuscriptStatements.transience_to_right
#print axioms ManuscriptStatements.record_uniform_tightness
