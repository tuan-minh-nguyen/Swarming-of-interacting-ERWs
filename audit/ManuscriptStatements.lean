import Swarm
import SwarmDiameter
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open Filter MeasureTheory Set
open Swarming.Uniform SwarmRestart SwarmFresh RawStrictTransport
open Swarming.Diameter
open scoped Topology BigOperators ENNReal

namespace ManuscriptStatements

attribute [local instance 10] Classical.propDecidable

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
        let f := fun n : ℕ =>
          ((Swarming.Trajectory.trajectory p m U n).pos i : ℝ) / (n : ℝ)
        κ ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧
          limsup f atTop ≤ 2 * p - 1 := by
  obtain ⟨κ, hκ, h⟩ := common_speed p m hp₀ hp₁ hm
  refine ⟨κ, hκ, ?_⟩
  intro N hN
  obtain ⟨v, hv, hv', hae⟩ := h N hN
  filter_upwards [hae] with U hU
  intro i
  dsimp only
  rw [(hU i).liminf_eq, (hU i).limsup_eq]
  exact ⟨hv, le_rfl, hv'⟩

-- Proposition diameter: the pathwise diameter divided by time tends to zero.
theorem sublinear_diameter (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    ∀ᵐ U ∂arrayMeasure N,
      Tendsto (fun n : ℕ => pathDiameter n (posPath p m U) / (n : ℝ))
        atTop (nhds 0) := by
  filter_upwards [DiamAssemblyHcomp.diam_actual (N := N) hp₀ hp₁ hm hN] with U hU
  change Tendsto (fun n : ℕ => ((LeaderDescent.spreadZ (DiamAssembly.XA p m U) n : ℤ) : ℝ) / (n : ℝ)) atTop (nhds 0)
  exact hU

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

-- A deterministic consequence of pointwise sublinear growth.
private theorem uniform_sublinear (f : ℕ → ℝ)
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ≤ n, f t ≤ ε * (n : ℝ) := by
  intro ε hε
  have he : ∀ᶠ t : ℕ in atTop, f t / (t : ℝ) < ε :=
    (tendsto_order.mp hf).2 ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp he
  let B : ℝ := ∑ t ∈ Finset.range (K + 1), |f t|
  have hB : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hε tendsto_natCast_atTop_atTop
  filter_upwards [hB.eventually (eventually_ge_atTop B)] with n hn
  intro t ht
  by_cases hsmall : t ≤ K
  · have hb : |f t| ≤ B :=
      Finset.single_le_sum (fun j _ => abs_nonneg (f j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hsmall))
    exact (le_abs_self _).trans (hb.trans hn)
  · have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hft := (div_lt_iff₀ htpos).mp (hK t (by omega))
    exact hft.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hε.le)

-- Proposition transience, including the maximum drawdown estimate.
theorem transience (N m : ℕ) (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (i : Fin N) :
    ∀ᵐ U ∂arrayMeasure N,
      Tendsto (fun n => (Swarming.Trajectory.trajectory p m U n).pos i) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ≤ n,
        (SwarmSpeed.runMax (fun k => (Swarming.Trajectory.trajectory p m U k).pos i) t : ℝ) -
          ((Swarming.Trajectory.trajectory p m U t).pos i : ℝ) ≤ ε * (n : ℝ) := by
  filter_upwards [transience_to_right N m p hN hm hp₀ hp₁ i,
    SwarmHosc.trajectory_hosc hp₀ hp₁ m N] with U htr hosc
  exact ⟨htr, uniform_sublinear _ (hosc i)⟩

-- Lemma record-tightness: duration and interval exceedance estimates.
theorem record_interval_tails (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let γ : ℝ := if m < N then 1 else 1 / 3
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ᶠ x : ℝ in atTop, limsup (fun r => (arrayMeasure N).real
        {U | recordIntervalExceeds (posPath p m U) r x}) atTop ≤ C * Real.exp (-c * x ^ γ)) ∧
      (∀ᶠ u : ℕ in atTop, limsup (fun r => (arrayMeasure N).real
        {U | (u : ℕ∞) < recordDuration (posPath p m U) r}) atTop ≤
        C * Real.exp (-c * (u : ℝ) ^ γ)) := by
  dsimp only
  by_cases h : m < N
  · rw [if_pos h]
    obtain ⟨B,T,C₀,L₀,hB,hT,_,_,K,c,hK,hc,hblock⟩ :=
      record_linear_block_failure_le (N := N) hp₀ hp₁ hm h
    obtain ⟨A,d,hA,hd,hE,hW⟩ :=
      record_interval_tails_le_of_block hp₀ hp₁ hm hN hB hT hK.le hc
        (γ := 1) (by norm_num) (by simpa only [Real.rpow_one] using hblock)
    refine ⟨A+1,d,by linarith,hd,?_,?_⟩
    · filter_upwards [hE] with x hx
      exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · filter_upwards [hW] with u hu
      exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · rw [if_neg h]
    obtain ⟨B,T,C₀,L₀,hB,hT,_,_,K,c,hK,hc,hblock⟩ :=
      record_cubic_block_failure_le (N := N) hp₀ hp₁ hm hN
    obtain ⟨A,d,hA,hd,hE,hW⟩ :=
      record_interval_tails_le_of_block hp₀ hp₁ hm hN hB hT hK.le hc
        (γ := 1/3) (by norm_num) hblock
    refine ⟨A+1,d,by linarith,hd,?_,?_⟩
    · filter_upwards [hE] with x hx
      exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · filter_upwards [hW] with u hu
      exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

-- Lemma spatial: exponential moments of h and G, and the two maximum estimates.
-- The spatial averages and the exponential moment of h-star are separate obligations.
theorem spatial_moments (N m : ℕ) (p : ℝ) (hp₀ : 1 / 2 < p)
    (hp₁ : p < 1) (hm : 2 ≤ m) (hN : 0 < N) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (j : Fin N) (x : ℕ),
      ∫⁻ U, ENNReal.ofReal (Real.exp
        (c * (SwarmMarks.hof p (SwarmLogRatio.siteMarksN p m U j) x +
          SwarmMarks.Gsup p (SwarmLogRatio.siteMarksN p m U j) x))) ∂(arrayMeasure N)
        ≤ ENNReal.ofReal C) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᵐ U ∂(arrayMeasure N),
      ∀ᶠ n : ℕ in atTop, ∀ j : Fin N, ∀ x ≤ n + 1,
        SwarmMarks.hof p (SwarmLogRatio.siteMarksN p m U j) x +
          SwarmMarks.Gsup p (SwarmLogRatio.siteMarksN p m U j) x ≤
          (3 / c) * Real.log ((n : ℝ) + 2)) ∧
    (∀ s : ℕ, s = 2 ∨ s = 4 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∫⁻ U, ENNReal.ofReal
        ((1 + SwarmMarks.YfunGN p N n hN (SwarmLogRatio.siteMarksN p m U)) ^ s)
          ∂(arrayMeasure N) ≤ ENNReal.ofReal (C * (Real.log ((n : ℝ) + 2)) ^ s)) := by
  obtain ⟨ha, hb⟩ := SwarmLogRatio.spatial_G_array (N := N) hp₀ hp₁ hm hN
  obtain ⟨c, hc, C, hC, hmoment⟩ := SwarmLogRatio.expmom_G_array (N := N) hp₀ hp₁ hm
  refine ⟨⟨c, C, hc, hC, hmoment⟩, ha, ?_⟩
  intro s hs
  exact hb s (by omega)

-- Lemma record-trial: integrated lower bound on each stopping-time slice.
theorem record_trial_slice (N m : ℕ) (p : ℝ) (hp₀ : 1 / 2 < p)
    (hp₁ : p < 1) (A : Finset (Fin N)) (hA : A.Nonempty)
    (y : ℤ) (hy : 0 ≤ y) (n : ℕ) (H : Set (Array N))
    (hH : MeasurableSet[Swarming.Enl.enlFilt p m n] H) :
    ENNReal.ofReal (1 - p) ^ ((2 * m - 1) * A.card) *
      arrayMeasure N (H ∩ {U : Array N |
        Swarming.Enl.sigmaA p m U hA y = (n : WithTop ℕ)}) ≤
      arrayMeasure N (H ∩ Swarming.Enl.GammaSet p m hA y) :=
  Swarming.Enl.GammaSet_cond_mass p hp₀.le hp₁ m A hA hy n hH

-- The initial diameter is bounded by the maximum within a record interval.
theorem record_diameter_probability_le_interval (N m : ℕ) [Nonempty (Fin N)]
    (p : ℝ) (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (r : ℕ) (x : ℝ) :
    (arrayMeasure N).real {U | x < pathDiameter (recordTime (posPath p m U) r).toNat
      (posPath p m U)} ≤
      (arrayMeasure N).real {U | recordIntervalExceeds (posPath p m U) r x} := by
  have hcover : ∀ᵐ U ∂arrayMeasure N,
      x < pathDiameter (recordTime (posPath p m U) r).toNat (posPath p m U) →
        recordIntervalExceeds (posPath p m U) r x := by
    filter_upwards [ClockFibre.ae_mem_reachAll (N := N) hp₀ hp₁ hm hN] with U hU hx
    have h₀ := recordTime_posPath_eq_of_mem_reachAll hU r
    have h₁ := recordTime_posPath_eq_of_mem_reachAll hU (r + 1)
    have hf : recordTime (posPath p m U) (r + 1) ≠ ⊤ := by
      rw [h₁]
      exact ENat.natCast_ne_top _
    have hlt := recordTime_lt_of_lt (posPath_zero p m U) (posPath_step p m U)
      (Nat.lt_succ_self r) hf
    refine ⟨(recordTime (posPath p m U) r).toNat, ?_, ?_, hx.le⟩
    · rw [h₀, ENat.toNat_natCast]
    · rw [h₀, ENat.toNat_natCast]
      rwa [h₀] at hlt
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)

-- The three assertions of Lemma record-tightness, in threshold form.
theorem record_tightness (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let γ : ℝ := if m < N then 1 else 1 / 3
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ᶠ x : ℝ in atTop, limsup (fun r => (arrayMeasure N).real
        {U | x < pathDiameter (recordTime (posPath p m U) r).toNat (posPath p m U)})
          atTop ≤ C * Real.exp (-c * x ^ γ)) ∧
      (∀ᶠ u : ℕ in atTop, limsup (fun r => (arrayMeasure N).real
        {U | (u : ℕ∞) < recordDuration (posPath p m U) r}) atTop ≤
          C * Real.exp (-c * (u : ℝ) ^ γ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ r : ℕ, (arrayMeasure N).real
        {U | (K : ℝ) < pathDiameter (recordTime (posPath p m U) r).toNat (posPath p m U)} ≤ ε) := by
  obtain ⟨C,c,hC,hc,hE,hW⟩ := record_interval_tails N m p hN hm hp₀ hp₁
  refine ⟨C,c,hC,hc,?_,hW,fun ε hε => record_uniform_tightness N m p hN hm hp₀ hp₁ ε hε⟩
  filter_upwards [hE] with x hx
  refine le_trans (limsup_le_limsup (Eventually.of_forall
    (fun r => record_diameter_probability_le_interval N m p hN hm hp₀ hp₁ r x))
    (isCoboundedUnder_le_of_le atTop (fun _ => measureReal_nonneg))
    ⟨1, eventually_map.mpr (Eventually.of_forall fun _ => measureReal_le_one)⟩) hx

-- Proposition max-occupation in its equivalent sum of probabilities formulation.
theorem regeneration_occupation (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let β : ℕ := if N = 2 then 2 else if m < N then 1 else 3
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      (∑' t : ℕ, (SwarmFB.seedCond (p := p) (m := m) (N := N)).real
        {U | t < firstTime p m U ∧ x ≤ pathDiameter t (posPath p m U)}) ≤
        Real.exp (-c * x ^ (1 / (β : ℝ))) := by
  dsimp only
  by_cases htwo : N = 2
  · subst N
    rw [if_pos rfl]
    obtain ⟨B,T,C₀,L₀,hB,hT,_,_,K,a,hK,ha,hblock⟩ :=
      record_cubic_block_failure_le (N := 2) hp₀ hp₁ hm le_rfl
    obtain ⟨H,d,hH,hd,_,hW⟩ := record_interval_tails_le_of_block hp₀ hp₁ hm le_rfl
      hB hT hK.le ha (by norm_num : (0 : ℝ) < 1 / 3) hblock
    obtain ⟨c,hc,hE⟩ := record_two_walker_exceedance_limsup_le hp₀ hp₁ hm hH hd hW
    exact eventually_regeneration_occupation_le_of_record_tails hp₀ hp₁ hm le_rfl
      (β := 2) (by decide) hc hd zero_le_one hH
      (by simpa only [Real.sqrt_eq_rpow, Nat.cast_ofNat, one_mul] using hE) hW
  · rw [if_neg htwo]
    by_cases h : m < N
    · rw [if_pos h]
      obtain ⟨B,T,C₀,L₀,hB,hT,_,_,K,c,hK,hc,hblock⟩ :=
        record_linear_block_failure_le (N := N) hp₀ hp₁ hm h
      obtain ⟨A,d,hA,hd,hE,hW⟩ := record_interval_tails_le_of_block hp₀ hp₁ hm hN
        hB hT hK.le hc (γ := 1) (by norm_num) (by simpa only [Real.rpow_one] using hblock)
      exact eventually_regeneration_occupation_le_of_record_tails hp₀ hp₁ hm hN
        (β := 1) (by decide) hd hd hA hA
        (by simpa only [Nat.cast_one, div_one] using hE)
        (by
          filter_upwards [hW, eventually_ge_atTop (1 : ℕ)] with u hu h₁
          exact hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast h₁) (by norm_num : (1 / 3 : ℝ) ≤ 1)) (neg_nonpos.mpr hd.le))) hA))
    · rw [if_neg h]
      obtain ⟨B,T,C₀,L₀,hB,hT,_,_,K,c,hK,hc,hblock⟩ :=
        record_cubic_block_failure_le (N := N) hp₀ hp₁ hm hN
      obtain ⟨A,d,hA,hd,hE,hW⟩ := record_interval_tails_le_of_block hp₀ hp₁ hm hN
        hB hT hK.le hc (by norm_num : (0 : ℝ) < 1 / 3) hblock
      exact eventually_regeneration_occupation_le_of_record_tails hp₀ hp₁ hm hN
        (β := 3) (by decide) hd hd hA hA hE hW

-- Lemma record-trial: uniform concentration on arbitrary nonnegative intervals.
theorem record_trial_concentration (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (a : ℤ), 0 ≤ a → ∀ M : ℕ, 1 ≤ M →
      (arrayMeasure N).real {U |
        ∃ (A : {A // A ∈ Swarming.Enl.properGroups N}) (u v : ℤ),
          a ≤ u ∧ u ≤ v ∧ v < a + (M : ℤ) ∧
          (((Finset.Icc u v).filter
            (fun y => U ∈ Swarming.Enl.GammaSet p m
              (Swarming.Enl.mem_properGroups.mp A.2).1 y)).card : ℝ)
            < (1 - p) ^ ((2 * m - 1) * A.1.card) * ((v - u).toNat + 1 : ℝ)
              - δ * M} ≤ C * Real.exp (-c * (M : ℝ)) := by
  classical
  obtain ⟨c,hc,h⟩ := gamma_trial_concentration hp₀.le hp₁
    (show 0 < m by omega) N 0 hδ
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp h
  refine ⟨c,Real.exp (c * (M₀ : ℝ)),hc,Real.exp_pos _,?_⟩
  intro a ha M hM
  have hC : 1 ≤ Real.exp (c * (M₀ : ℝ)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc.le (Nat.cast_nonneg _))
  by_cases hlarge : M₀ ≤ M
  · let r : ℤ := a + 3 * (M : ℤ)
    have hr : ((0 + 3) * M : ℤ) ≤ r := by dsimp [r]; omega
    have hb := hM₀ M hlarge r hr
    apply le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (hb.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC))
    intro U hU
    obtain ⟨A,u,v,hu,huv,hv,hbad⟩ := hU
    have hab : (u,v) ∈ Swarming.Enl.ambFamily r 0 M := by
      apply Swarming.Enl.mem_ambFamily_iff.mpr
      refine ⟨?_,huv,?_⟩
      · simp only [Swarming.Enl.ambLo, r, Nat.cast_mul, Nat.cast_ofNat, zero_add]
        omega
      · simp only [Swarming.Enl.ambHi, r, Nat.cast_mul, Nat.cast_ofNat, zero_add]
        omega
    exact Set.mem_biUnion (Finset.mem_attach _ A)
      (Set.mem_biUnion hab hbad)
  · have hle : (M : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : M ≤ M₀)
    refine measureReal_le_one.trans ?_
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hle hc.le])


-- The time integral of the occupation count equals the sum of the probabilities.
private theorem tsum_measure_before_eq_lintegral_count
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {T : Ω → ℕ}
    (hT : Measurable T) (A : ℕ → Set Ω) (hA : ∀ t, MeasurableSet (A t)) :
    (∑' t : ℕ, μ {ω | t < T ω ∧ ω ∈ A t}) =
      ∫⁻ ω, ∑ t ∈ Finset.range (T ω), (A t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
  let B (t : ℕ) := {ω | t < T ω ∧ ω ∈ A t}
  have hB (t : ℕ) : MeasurableSet (B t) := (measurableSet_Ioi.preimage hT).inter (hA t)
  change (∑' t, μ (B t)) = _
  have he : (∑' t : ℕ, μ (B t)) =
      ∫⁻ ω, ∑' t : ℕ, (B t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
    rw [lintegral_tsum (fun t => (measurable_const.indicator (hB t)).aemeasurable)]
    exact tsum_congr fun t => (lintegral_indicator_one (hB t)).symm
  rw [he]
  apply lintegral_congr
  intro ω
  rw [tsum_eq_sum (s := Finset.range (T ω))]
  · exact Finset.sum_congr rfl (fun t ht => by
      have h : t < T ω := Finset.mem_range.mp ht
      have heq : ω ∈ B t ↔ ω ∈ A t := and_iff_right h
      by_cases hm : ω ∈ A t
      · rw [Set.indicator_of_mem (heq.mpr hm), Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem (mt heq.mp hm), Set.indicator_of_notMem hm])
  · intro t ht
    exact Set.indicator_of_notMem (fun hw => ht (Finset.mem_range.mpr hw.1)) _

-- Proposition max-occupation, with the expectation written as a nonnegative integral.
theorem regeneration_occupation_expectation (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let β : ℕ := if N = 2 then 2 else if m < N then 1 else 3
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      (∫⁻ U, ∑ t ∈ Finset.range (firstTime p m U),
        ({V : Array N | x ≤ pathDiameter t (posPath p m V)} : Set (Array N)).indicator
          (fun _ => (1 : ℝ≥0∞)) U ∂(SwarmFB.seedCond (p := p) (m := m) (N := N))).toReal
        ≤ Real.exp (-c * x ^ (1 / (β : ℝ))) := by
  obtain ⟨c,hc,h⟩ := regeneration_occupation N m p hN hm hp₀ hp₁
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with x hx
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let _ : IsProbabilityMeasure μ := SwarmFB.seedCond_isProbabilityMeasure
    (SwarmSeed.strictPos_measure_ne_zero hp₀ hp₁ hm hN)
  have he := tsum_measure_before_eq_lintegral_count μ
    (measurable_firstTime (N := N) p m)
    (fun t => {U : Array N | x ≤ pathDiameter t (posPath p m U)})
    (fun t => ((measurable_pathDiameter t).comp (measurable_posPath p m N)) measurableSet_Ici)
  rw [← he, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top μ _)]
  exact hx

-- Lemma extremal-coalescence, maximum case with the exact initial diameter.
theorem extremal_coalescence_max (N : ℕ) [Nonempty (Fin N)]
    (x : Fin N → ℝ → ℝ) (s₀ C T : ℝ) (hC : 0 ≤ C)
    (hm : FluidMerge.FluidMotionOn x s₀ T)
    (hp : FluidJoin.LeaderPersist x s₀ T)
    (hj : FluidMerge.JoinRuleFrom x s₀ C T)
    (hT : s₀ + FluidMerge.fluidGap (fun i => x i s₀) * ((1+C)^(N-1)-1) < T) :
    ∀ t, s₀ + FluidMerge.fluidGap (fun i => x i s₀) * ((1+C)^(N-1)-1) ≤ t →
      t ≤ T → ∀ i j, x i t = x j t := by
  let D := FluidMerge.fluidGap (fun i => x i s₀)
  let a := s₀ - (D - 1)
  let z : Fin N → ℝ → ℝ := fun i t => x i (t + a)
  have hstart : D - 1 + a = s₀ := by dsimp [a]; ring
  have hd : FluidMerge.fluidGap (fun i => z i (D-1)) = D := by
    simp only [z, hstart, D]
  have hmove : FluidMerge.FluidMotionOn z (D-1) (T-a) := by
    intro i s t hs hst ht
    have h := hm i (s+a) (t+a) (by linarith only [hs,hstart]) (by linarith only [hst])
      (by linarith only [ht])
    dsimp only [z]
    constructor
    · exact h.1
    · linarith only [h.2]
  have hpersist : FluidJoin.LeaderPersist z (D-1) (T-a) := by
    intro s t hs hst ht
    exact hp (s+a) (t+a) (by linarith only [hs,hstart]) (by linarith only [hst])
      (by linarith only [ht])
  have hjoin : FluidMerge.JoinRuleFrom z (D-1) C (T-a) := by
    intro s hs hproper hdeadline
    change s + C * FluidMerge.fluidGap (fun i => x i (s+a)) < T-a at hdeadline
    obtain ⟨u,hu,hbound,hsub⟩ := hj (s+a) (by linarith only [hs,hstart])
      hproper (by linarith only [hdeadline])
    refine ⟨u-a,by linarith only [hu],?_,?_⟩
    · change u-a ≤ s + C * FluidMerge.fluidGap (fun i => x i (s+a))
      linarith only [hbound]
    · have he : u-a+a=u := by ring
      simpa only [z,he] using hsub
  have hlim : D * (1+C)^(Fintype.card (Fin N)-1)-1 < T-a := by
    rw [Fintype.card_fin]
    change s₀ + D * ((1+C)^(N-1)-1) < T at hT
    dsimp only [a]
    linarith only [hT]
  obtain ⟨u,_,hu,hcoal⟩ := exists_coalescence_of_leaderPersist hpersist hmove hjoin
    (FluidMerge.fluidGap_nonneg _) hC hlim le_rfl hd.le
  intro t ht htT i j
  rw [Fintype.card_fin] at hu
  change s₀ + D * ((1+C)^(N-1)-1) ≤ t at ht
  have hut : u ≤ t-a := by dsimp only [a]; linarith only [hu,ht]
  have he := hcoal (t-a) hut (by linarith only [htT]) i j
  have hshift : t-a+a=t := by ring
  simpa only [z,hshift] using he


-- Lemma extremal-coalescence, minimum case.
theorem extremal_coalescence_min (N : ℕ) [Nonempty (Fin N)]
    (x : Fin N → ℝ → ℝ) (s₀ C T : ℝ) (hC : 0 ≤ C)
    (hm : FluidMerge.FluidMotionOn x s₀ T)
    (hp : ∀ s t, s₀ ≤ s → s ≤ t → t ≤ T →
      (Finset.univ.filter (fun i => x i s = FluidMerge.fluidMin (fun j => x j s))) ⊆
      (Finset.univ.filter (fun i => x i t = FluidMerge.fluidMin (fun j => x j t))))
    (hj : ∀ s, s₀ ≤ s →
      (Finset.univ.filter (fun i => x i s = FluidMerge.fluidMin (fun j => x j s))) ≠ Finset.univ →
      s + C * FluidMerge.fluidGap (fun i => x i s) < T →
      ∃ u, s < u ∧ u ≤ s + C * FluidMerge.fluidGap (fun i => x i s) ∧
        (Finset.univ.filter (fun i => x i s = FluidMerge.fluidMin (fun j => x j s))) ⊂
        (Finset.univ.filter (fun i => x i u = FluidMerge.fluidMin (fun j => x j u))))
    (hT : s₀ + FluidMerge.fluidGap (fun i => x i s₀) * ((1+C)^(N-1)-1) < T) :
    ∀ t, s₀ + FluidMerge.fluidGap (fun i => x i s₀) * ((1+C)^(N-1)-1) ≤ t →
      t ≤ T → ∀ i j, x i t = x j t := by
  classical
  let y : Fin N → ℝ → ℝ := fun i t => t - x i t
  have hmax (t : ℝ) : FluidMerge.fluidMax (fun i => y i t) =
      t - FluidMerge.fluidMin (fun i => x i t) := by
    unfold FluidMerge.fluidMax FluidMerge.fluidMin
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      exact sub_le_sub_left (Finset.inf'_le (fun j => x j t) hi) t
    · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf'
        (s := (Finset.univ : Finset (Fin N))) Finset.univ_nonempty (fun i => x i t)
      rw [he]
      exact Finset.le_sup' (fun i => y i t) hi
  have hmin (t : ℝ) : FluidMerge.fluidMin (fun i => y i t) =
      t - FluidMerge.fluidMax (fun i => x i t) := by
    unfold FluidMerge.fluidMin FluidMerge.fluidMax
    apply le_antisymm
    · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup'
        (s := (Finset.univ : Finset (Fin N))) Finset.univ_nonempty (fun i => x i t)
      rw [he]
      exact Finset.inf'_le (fun i => y i t) hi
    · apply Finset.le_inf'
      intro i hi
      exact sub_le_sub_left (Finset.le_sup' (fun j => x j t) hi) t
  have hgap (t : ℝ) : FluidMerge.fluidGap (fun i => y i t) =
      FluidMerge.fluidGap (fun i => x i t) := by
    unfold FluidMerge.fluidGap
    rw [hmax,hmin]
    ring
  have hlead (t : ℝ) : FluidMerge.leaders (fun i => y i t) =
      Finset.univ.filter (fun i => x i t = FluidMerge.fluidMin (fun j => x j t)) := by
    ext i
    simp only [FluidMerge.mem_leaders, hmax, Finset.mem_filter, Finset.mem_univ, true_and]
    change t - x i t = t - FluidMerge.fluidMin (fun j => x j t) ↔ _
    constructor <;> intro h <;> linarith
  have hmove : FluidMerge.FluidMotionOn y s₀ T := by
    intro i s t hs hst ht
    obtain ⟨h₁,h₂⟩ := hm i s t hs hst ht
    dsimp only [y]
    constructor <;> linarith
  have hpersist : FluidJoin.LeaderPersist y s₀ T := by
    intro s t hs hst ht
    rw [hlead,hlead]
    exact hp s t hs hst ht
  have hjoin : FluidMerge.JoinRuleFrom y s₀ C T := by
    intro s hs hproper hdeadline
    rw [hlead] at hproper
    rw [hgap] at hdeadline
    obtain ⟨u,hu,hbound,hsub⟩ := hj s hs hproper hdeadline
    refine ⟨u,hu.le,?_,?_⟩
    · rw [hgap]
      exact hbound
    · rw [hlead,hlead]
      exact hsub
  have hTy : s₀ + FluidMerge.fluidGap (fun i => y i s₀) * ((1+C)^(N-1)-1) < T := by
    rw [hgap]
    exact hT
  intro t ht htT i j
  have hty : s₀ + FluidMerge.fluidGap (fun i => y i s₀) * ((1+C)^(N-1)-1) ≤ t := by
    rw [hgap]
    exact ht
  have he := extremal_coalescence_max N y s₀ C T hC hmove hpersist hjoin hTy t hty htT i j
  change t - x i t = t - x j t at he
  linarith


-- Lemma record-trial: the integrated conditional inequality for every event
-- measurable at the group first hitting time (all finite time slices).
theorem record_trial_stopped (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (A : Finset (Fin N)) (hA : A.Nonempty)
    (y : ℤ) (hy : 0 ≤ y) (H : Set (Array N))
    (hH : ∀ n : ℕ, MeasurableSet[Swarming.Enl.enlFilt p m n]
      (H ∩ {U : Array N | Swarming.Enl.sigmaA p m U hA y = (n : WithTop ℕ)})) :
    ENNReal.ofReal (1-p) ^ ((2*m-1)*A.card) * arrayMeasure N H ≤
      arrayMeasure N (H ∩ Swarming.Enl.GammaSet p m hA y) := by
  classical
  let μ := arrayMeasure N
  let E (n : ℕ) := H ∩ {U : Array N |
    Swarming.Enl.sigmaA p m U hA y = (n : WithTop ℕ)}
  let G := Swarming.Enl.GammaSet p m hA y
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (Swarming.Enl.enlFilt (N := N) p m).le n _ (hH n)
  have hG : MeasurableSet G := Swarming.Enl.measurableSet_GammaSet m A hA y
  have hd : Pairwise (fun n k => Disjoint (E n) (E k)) := by
    intro n k hne
    exact Set.disjoint_left.mpr (fun U hn hk => hne (WithTop.coe_injective (hn.2.symm.trans hk.2)))
  have hd' : Pairwise (fun n k => Disjoint (E n ∩ G) (E k ∩ G)) :=
    fun _ _ hne => (hd hne).mono Set.inter_subset_left Set.inter_subset_left
  have hcover : ∀ᵐ U ∂μ, U ∈ (⋃ n, E n) ↔ U ∈ H := by
    filter_upwards [Swarming.Enl.ae_sigmaA_ne_top hp₀.le m A hA hy] with U hU
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      exact hn.1
    · intro h
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hU
      exact Set.mem_iUnion.mpr ⟨n,h,hn.symm⟩
  have he : μ (⋃ n, E n) = μ H := measure_congr (hcover.mono fun _ h => propext h)
  have hstep (n : ℕ) : ENNReal.ofReal (1-p) ^ ((2*m-1)*A.card) * μ (E n) ≤
      μ (E n ∩ G) := by
    have h := record_trial_slice N m p hp₀ hp₁ A hA y hy n (E n) (hH n)
    have hi : E n ∩ {U : Array N | Swarming.Enl.sigmaA p m U hA y = (n : WithTop ℕ)} = E n :=
      Set.inter_eq_left.mpr Set.inter_subset_right
    rwa [hi] at h
  calc
    _ = ENNReal.ofReal (1-p) ^ ((2*m-1)*A.card) * μ (⋃ n, E n) := by rw [he]
    _ = ∑' n, ENNReal.ofReal (1-p) ^ ((2*m-1)*A.card) * μ (E n) := by
      rw [measure_iUnion hd hE, ENNReal.tsum_mul_left]
    _ ≤ ∑' n, μ (E n ∩ G) := ENNReal.tsum_le_tsum hstep
    _ = μ (⋃ n, E n ∩ G) := (measure_iUnion hd' (fun n => (hE n).inter hG)).symm
    _ ≤ μ (H ∩ G) := measure_mono (Set.iUnion_subset fun n => Set.inter_subset_inter_left _ Set.inter_subset_left)


-- Proposition regen: existence, translated future law, and finite first moments.
-- Independence of the translated finite paths is audited separately.
theorem regeneration_basic (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let μstar := SwarmFB.seedCond (p := p) (m := m) (N := N)
    0 < arrayMeasure N (SwarmFB.seedSet (p := p) (m := m) (N := N)) ∧
      (∀ᵐ U ∂arrayMeasure N, RegenPath.D (posPath p m U) ≠ ⊤) ∧
      (arrayMeasure N).map (firstFutureZ p m) = μstar.map (posPath p m) ∧
      Integrable (fun U : Array N => (firstLevel p m U : ℝ)) μstar ∧
      Integrable (fun U : Array N => (firstTime p m U : ℝ)) μstar ∧
      0 < μstar.real {U | firstTime p m U = 1} := by
  dsimp only
  let μstar := SwarmFB.seedCond (p := p) (m := m) (N := N)
  have hN₀ : 0 < N := by omega
  have hV := SwarmSeed.strictPos_measure_ne_zero hp₀ hp₁ hm hN
  let _ : IsProbabilityMeasure μstar := SwarmFB.seedCond_isProbabilityMeasure hV
  have htight := M4Blk.dT_tight p m hp₀ hp₁ hm N hN
  obtain ⟨π,hπ,hinv⟩ := SwarmDTR.exists_invariant_of_dT_tight hp₀ hp₁
    (by omega : 1 ≤ m) hN₀ htight
  let _ : IsProbabilityMeasure π := hπ
  obtain ⟨hfull,_,hreg,_⟩ :=
    ActualNeutralCapstone.actual_neutral_regenLaw_of_invariant_derived_level hp₀ hp₁ hm hN π hinv
  have hD_eq : firstLevel (N := N) p m =ᵐ[μstar] NeutralRegen.selectedD p m N 0 := by
    filter_upwards [NeutralRegen.ae_all_chain hN₀ hfull hV] with U hU
    exact (firstRegeneration_eq_selected_zero hN₀ (hU 1)).1
  have hT_eq : firstTime (N := N) p m =ᵐ[μstar] NeutralRegen.selectedT p m N 0 := by
    filter_upwards [NeutralRegen.ae_all_chain hN₀ hfull hV] with U hU
    exact (firstRegeneration_eq_selected_zero hN₀ (hU 1)).2
  refine ⟨pos_iff_ne_zero.mpr hV, ae_first_regeneration_finite hp₀ hp₁ hm hN,
    map_firstFutureZ_eq hp₀ hp₁ hm hN, ?_, ?_, ?_⟩
  · exact (hreg.1 0).congr (hD_eq.symm.mono (fun _ h => congrArg (fun t : ℕ => (t : ℝ)) h))
  · exact (hreg.2.1 0).congr (hT_eq.symm.mono (fun _ h => congrArg (fun t : ℕ => (t : ℝ)) h))
  · exact (seedCond_first_regeneration_one_pos hN₀ hV).trans_le
      (measureReal_mono (fun _ h => h.2) (measure_ne_top μstar _))


section Crossing

open Swarming Swarming.Trajectory Swarming.Enl Swarming.StepCross SwarmSpeed SwarmSpeed.Frozen SwarmDischarge SwarmStop SwarmBad

-- Lemma crossing, deterministic time, for every measurable subevent of
-- the starting-position and already-visited condition, including b0 = 0.
theorem crossing_at_time (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (i j : Fin N) (hij : i ≠ j)
    (b0 b1 s : ℕ) (hb : b0 < b1) (A : Set (Array N))
    (hA : MeasurableSet[Swarming.Enl.enlFilt p m s] A)
    (hsub : A ⊆ {U : Array N | badPos p m U i j (b1 : ℤ) s}) :
    (arrayMeasure N).real ({U : Array N |
      ∃ n : ℕ, (trajectory p m U (s+n)).pos i = (b0 : ℤ) ∧
        ∀ k < n, (trajectory p m U (s+k)).pos i ≠ (b1 : ℤ)+1} ∩ A) ≤
      ∫ U in A, R (windowWeight p m j U) b0 b1 ∂(arrayMeasure N) := by
  have hA₀ : MeasurableSet A := (Swarming.Enl.enlFilt (N := N) p m).le s _ hA
  have hF := subset_frozen_cross_prob_hitsBefore_le_R p m hp₀ hp₁ i j hA hsub hb hij
  have hEq : (∫ U in A, R (revealedWF p m j s U) b0 b1 ∂(arrayMeasure N)) =
      ∫ U in A, R (windowWeight p m j U) b0 b1 ∂(arrayMeasure N) := by
    refine setIntegral_congr_fun hA₀ (fun U hU => ?_)
    exact (SwarmBad.windowPotential_eq_revealed_nat hp₀.le m s b0 b1 (hsub hU)).symm
  rw [← hEq]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hF
  rintro U ⟨⟨n,hn,hprev⟩,hUA⟩
  have hbad := hsub hUA
  have hstop : exitAfterStart p m i b0 b1 s U ≤ ((s+n : ℕ) : WithTop ℕ) := by
    by_contra h
    have hlt : ((s+n : ℕ) : WithTop ℕ) < exitAfterStart p m i b0 b1 s U :=
      lt_of_not_ge h
    have hinter := trajExit_interior (N := N) (i := i) (lo := (b0 : ℤ)) (hi := (b1 : ℤ)+1) (σ := fun _ => (s : WithTop ℕ))
      (U := U) (k := s+n) p m (by exact_mod_cast (Nat.le_add_right s n)) hlt
    omega
  have hne : exitAfterStart p m i b0 b1 s U ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hstop
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hne
  have hr' : exitAfterStart p m i b0 b1 s U = (r : WithTop ℕ) := hr.symm
  rw [hr'] at hstop
  have hsr : s ≤ r := by
    have h := exitAfterStart_le p m i b0 b1 s U
    rw [hr'] at h
    exact_mod_cast h
  have hrn : r ≤ s+n := by exact_mod_cast hstop
  have hneTop : (trajectory p m U r).pos i ≠ (b1 : ℤ)+1 := by
    intro ht
    by_cases he : r = s+n
    · rw [he, hn] at ht
      omega
    · have h := hprev (r-s) (by omega)
      rw [Nat.add_sub_of_le hsr] at h
      exact h ht
  have hpos : (trajectory p m U r).pos i = (b0 : ℤ) := by
    rcases exit_eq_boundary p m i hb hbad.1 hr' with hbottom | htop
    · exact hbottom
    · exact False.elim (hneTop htop)
  refine ⟨⟨r-s,?_,?_⟩,hUA⟩
  · change Xtil p m i b0 b1 s A (s+(r-s)) U = b0
    rw [Nat.add_sub_of_le hsr, Xtil_of_mem hsr hUA]
    have hz : zWalk p m i b0 b1 s r U = (trajectory p m U r).pos i := by
      calc
        _ = (trajectory p m U (exitAfterStart p m i b0 b1 s U).untopA).pos i :=
          stoppedProcess_eq_of_ge (by rw [hr']; exact le_rfl)
        _ = _ := congrArg (fun t : WithTop ℕ => (trajectory p m U t.untopA).pos i) hr'
    change (zWalk p m i b0 b1 s r U).toNat = b0
    rw [hz,hpos]
    simp
  · intro k hk
    change Xtil p m i b0 b1 s A (s+k) U ≠ b1+1
    have hlt : ((s+k : ℕ) : WithTop ℕ) < exitAfterStart p m i b0 b1 s U := by
      rw [hr']
      exact_mod_cast (by omega : s+k < r)
    have hcur := nWalk_current_of_not_stopped p m i
      (b0 := b0) (b1 := b1) (s := s) (n := s+k) (U := U) (by omega) hlt
    rw [Xtil_of_mem (A := A) (by omega) hUA]
    intro h
    have he := congrArg (fun z : ℕ => (z : ℤ)) h
    rw [Nat.cast_add, Nat.cast_one, hcur] at he
    exact hprev k (by omega) he


-- Lemma crossing in integrated form at an arbitrary finite stopping time.
-- Its time slices are measured in the enlarged filtration.
theorem crossing_stopped (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (i j : Fin N) (hij : i ≠ j)
    (b0 b1 : ℕ) (hb : b0 < b1) (S : Array N → ℕ) (A : Set (Array N))
    (hA : ∀ s, MeasurableSet[Swarming.Enl.enlFilt p m s] (A ∩ {U | S U = s}))
    (hsub : ∀ U ∈ A, badPos p m U i j (b1 : ℤ) (S U)) :
    (arrayMeasure N).real ({U : Array N |
      ∃ n : ℕ, (trajectory p m U (S U+n)).pos i = (b0 : ℤ) ∧
        ∀ k < n, (trajectory p m U (S U+k)).pos i ≠ (b1 : ℤ)+1} ∩ A) ≤
      ∫ U in A, R (windowWeight p m j U) b0 b1 ∂(arrayMeasure N) := by
  classical
  let μ := arrayMeasure N
  let E (s : ℕ) := A ∩ {U | S U = s}
  let C (s : ℕ) := {U : Array N |
      ∃ n : ℕ, (trajectory p m U (s+n)).pos i = (b0 : ℤ) ∧
        ∀ k < n, (trajectory p m U (s+k)).pos i ≠ (b1 : ℤ)+1} ∩ E s
  let B := {U : Array N |
      ∃ n : ℕ, (trajectory p m U (S U+n)).pos i = (b0 : ℤ) ∧
        ∀ k < n, (trajectory p m U (S U+k)).pos i ≠ (b1 : ℤ)+1} ∩ A
  let F (U : Array N) := R (windowWeight p m j U) b0 b1
  have hE (s : ℕ) : MeasurableSet (E s) := (Swarming.Enl.enlFilt (N := N) p m).le s _ (hA s)
  have hEeq : (⋃ s, E s) = A := by
    ext U
    simp [E, ← Set.inter_iUnion]
  have hd : Pairwise (fun s t => Disjoint (E s) (E t)) := by
    intro s t hne
    exact Set.disjoint_left.mpr (fun U hs ht => hne (hs.2.symm.trans ht.2))
  have hBsub : B ⊆ ⋃ s, C s := by
    rintro U ⟨hU,hUA⟩
    exact Set.mem_iUnion.mpr ⟨S U,hU,hUA,rfl⟩
  have hint : Integrable F μ := by
    refine Integrable.of_bound (measurable_windowPotential p m j b0 b1).aestronglyMeasurable 1 ?_
    filter_upwards with U
    change ‖R (windowWeight p m j U) b0 b1‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (windowPotential_bounds hp₀.le hp₁ j b0 b1 U).1]
    exact (windowPotential_bounds hp₀.le hp₁ j b0 b1 U).2
  have hn (U : Array N) : 0 ≤ F U := (windowPotential_bounds hp₀.le hp₁ j b0 b1 U).1
  have hstep (s : ℕ) : μ (C s) ≤ ∫⁻ U in E s, ENNReal.ofReal (F U) ∂μ := by
    have hsub' : E s ⊆ {U : Array N | badPos p m U i j (b1 : ℤ) s} := by
      intro U hU
      have he : S U = s := hU.2
      rw [← he]
      exact hsub U hU.1
    have h := crossing_at_time N m p hp₀ hp₁ i j hij b0 b1 s hb (E s) (hA s) hsub'
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall hn)]
    exact measure_le_ofReal_of_real_le h
  have hbound : μ B ≤ ∫⁻ U in A, ENNReal.ofReal (F U) ∂μ := by
    calc
      _ ≤ μ (⋃ s, C s) := measure_mono hBsub
      _ ≤ ∑' s, μ (C s) := measure_iUnion_le _
      _ ≤ ∑' s, ∫⁻ U in E s, ENNReal.ofReal (F U) ∂μ := ENNReal.tsum_le_tsum hstep
      _ = _ := by rw [← lintegral_iUnion hE hd, hEeq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall hn)] at hbound
  have hpos : 0 ≤ ∫ U in A, F U ∂μ := integral_nonneg hn
  simpa only [Measure.real_def, ENNReal.toReal_ofReal hpos] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end Crossing


-- Lemma spatial: both spatial averages, with constants independent of N.
theorem spatial_averages (p : ℝ) (m : ℕ) (hp₀ : 1 / 2 < p)
    (hp₁ : p < 1) (hm : 2 ≤ m) :
    let a : ℝ := 1 - (2*p-1)*(1-p)^(m-1)/p
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ᵐ U ∂arrayMeasure N, ∀ j : Fin N,
      Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
        ∑ k ∈ Finset.range r, SwarmMarks.hof p (SwarmLogRatio.siteMarksN p m U j) k)
        atTop (nhds ((1+a)/(1-a))) ∧
      limsup (fun r : ℕ => (r : ℝ)⁻¹ *
        ∑ k ∈ Finset.range r, (SwarmMarks.hof p (SwarmLogRatio.siteMarksN p m U j) k)^2)
        atTop ≤ C := by
  dsimp only
  let K := SwarmSpatialSq.Ksq p ((1-p)^(m-1))
  refine ⟨|K|+1,by positivity,?_⟩
  intro N
  have hp : 0 < p := by linarith
  have hfirst : ∀ᵐ U ∂arrayMeasure N, ∀ j : Fin N,
      Tendsto (fun r : ℕ => (r : ℝ)⁻¹ *
        ∑ k ∈ Finset.range r, SwarmMarks.hof p (SwarmLogRatio.siteMarksN p m U j) k)
        atTop (nhds (SwarmSpatial.targetParam p m)) := by
    apply (ae_all_iff (μ := arrayMeasure N) (ι := Fin N)).mpr
    intro j
    exact (SwarmLogRatio.measurePreserving_siteMarks hp hp₁ m j).quasiMeasurePreserving.ae
      (SwarmSpatial.spav_unconditional hp₀ hp₁ hm)
  filter_upwards [hfirst, SwarmSpatialSq.tendsto_hof_sq_average_array (N := N) hp₀ hp₁ hm] with U h₁ h₂
  intro j
  refine ⟨?_,?_⟩
  · exact h₁ j
  · rw [(h₂ j).limsup_eq]
    exact (le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)

-- Lemma max-trial: a deterministic duration and the three exponents.
-- The endpoint event below is contained in the running maximum event.
section Trials
open Swarming.Enl

theorem max_trial_stopped (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (hN : 2 ≤ N) :
    let β : ℕ := if N = 2 then 2 else if m < N then 1 else 3
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ C * (L : ℝ)^3 ∧
      ∀ (S : Array N → ℕ) (G : Set (Array N)),
        (∀ n, MeasurableSet[enlMeas p m n] (G ∩ {U | S U = n})) →
        (∀ U ∈ G, ∃ r : ℤ, RecordAt p m U (S U) r) →
        Real.exp (-C * (L : ℝ)) * (arrayMeasure N).real G ≤
          (arrayMeasure N).real (G ∩ {U | ∃ u ≤ d,
            a * (L : ℝ)^β ≤ pathDiameter (S U + u) (posPath p m U)}) := by
  dsimp only
  have hp : 0 < 1 - p := by linarith
  have hlog : Real.log (1-p) < 0 := Real.log_neg hp (by linarith)
  have hdet : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ 5 * (L : ℝ)^3 ∧
      ∀ (n : ℕ) (G : Set (Array N)), MeasurableSet[enlMeas p m n] G →
        (∀ U ∈ G, ∃ r : ℤ, RecordAt p m U n r) →
        Real.exp (-C * (L : ℝ)) * (arrayMeasure N).real G ≤
          (arrayMeasure N).real (G ∩ {U |
            a * (L : ℝ)^(if N = 2 then 2 else if m < N then 1 else 3 : ℕ) ≤
              pathDiameter (n + d) (posPath p m U)}) := by
    have hd (L : ℕ) (hL : 1 ≤ L) :
        (↑(4 * L + L^3 : ℕ) : ℝ) ≤ 5 * (L : ℝ)^3 := by
      have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have h : (L : ℝ) ≤ (L : ℝ)^3 := by
        simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : (1 : ℕ) ≤ 3)
      push_cast
      linarith
    by_cases ht : N = 2
    · subst N
      simp only [if_pos rfl]
      refine ⟨1,16-8*Real.log (1-p),one_pos,by linarith,?_⟩
      filter_upwards [eventually_ge_atTop (8 : ℕ)] with L hL
      refine ⟨4*L+L^3,by omega,hd L (by omega),?_⟩
      intro n G hG hrec
      have h := two_walker_exp_trial_mass_ge hp₀ hp₁ hm n hL hG hrec
      apply h.trans (measureReal_mono ?_ (measure_ne_top _ _))
      rintro U ⟨hU,hD⟩
      exact ⟨hU,by simpa only [Set.mem_ofPred_eq, one_mul, if_true] using
        (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) L)).trans hD⟩
    by_cases hl : m < N
    · simp only [if_neg ht, if_pos hl]
      refine ⟨1,-2*Real.log (1-p),one_pos,by linarith,?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
      have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have hL' : (L : ℝ) ≤ (L : ℝ)^3 := by
        simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : (1 : ℕ) ≤ 3)
      refine ⟨L,hL,by linarith,?_⟩
      intro n G hG hrec
      have h := linear_trial_mass_ge hp₀.le hp₁ hN n L hG (fun U hU i j => by
        obtain ⟨r,hr⟩ := hrec U hU
        exact (hr.2 i).trans (hr.2 j).symm)
      have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp.le] at h'
      have he : (1-p)^(L*2) = Real.exp (-(-2*Real.log (1-p))*(L : ℝ)) := by
        rw [show -(-2*Real.log (1-p))*(L : ℝ) = (↑(L*2 : ℕ) : ℝ)*Real.log (1-p)
          by push_cast; ring, Real.exp_nat_mul, Real.exp_log hp]
      rw [he] at h'
      apply h'.trans (measureReal_mono ?_ (measure_ne_top _ _))
      rintro U ⟨hU,hD⟩
      refine ⟨hU,?_⟩
      change 1*(L : ℝ)^(1 : ℕ) ≤ pathDiameter (n+L) (posPath p m U)
      change 2*(L : ℝ) ≤ pathDiameter (n+L) (posPath p m U) at hD
      rw [pow_one]
      linarith [Nat.cast_nonneg (α := ℝ) L]
    simp only [if_neg ht,if_neg hl]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show N ≠ 0 by omega)
    obtain ⟨a,C,ha,hC,h⟩ := exists_cubic_trial_mass_ge (N := n) hp₀ hp₁
      (by omega : 2 ≤ n) (by omega : n+1 ≤ m)
    refine ⟨a,C,ha,hC,?_⟩
    filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with L hL h₁
    exact ⟨4*L+L^3,by omega,hd L h₁,fun t G hG hrec => hL t hG hrec⟩
  obtain ⟨a,C,ha,hC,h⟩ := hdet
  refine ⟨a,max C 5,ha,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  filter_upwards [h] with L hL
  obtain ⟨d,hd₀,hd,htrial⟩ := hL
  refine ⟨d,hd₀,hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),?_⟩
  intro S G hG hrec
  let β : ℕ := if N = 2 then 2 else if m < N then 1 else 3
  let B (n : ℕ) := {U : Array N | a*(L : ℝ)^β ≤ pathDiameter (n+d) (posPath p m U)}
  have hs := stopped_trial_mass_ge (μ := arrayMeasure N) (B := B) S
    (Real.exp_pos (-C*(L : ℝ))).le
    (fun n => enlMeas_le p m n _ (hG n))
    (fun n => ((measurable_pathDiameter (n+d)).comp
      (measurable_posPath p m N)) measurableSet_Ici)
    (fun n => htrial n _ (hG n) (fun U hU => by
      have hr := hrec U hU.1
      have hn : S U = n := hU.2
      rwa [hn] at hr))
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg).trans
    (hs.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (Nat.cast_nonneg _)
  · rintro U ⟨hU,hD⟩
    exact ⟨hU,d,le_rfl,hD⟩

end Trials


section StoppedOccupation

open Finset Swarming.Trajectory Swarming.Model Swarming.Transition SwarmRecordMeas.Actual PaperBlock Loccoord

variable {N : ℕ} [Nonempty (Fin N)]

theorem stopped_weighted_jump_failure_le_exp
    {p : ℝ} (hp₀ : (1 : ℝ) / 2 < p) (hp₁ : p < 1) (m T : ℕ) (hT : 1 ≤ T)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ (σ : Array N → ℕ) (f : ℕ → Fin N → Array N → ℝ),
      (∀ t, MeasurableSet[Swarming.Enl.enlFilt p m t] {U | σ U ≤ t}) →
      (∀ n i, Measurable[Swarming.Enl.enlFilt p m n] (f n i)) →
      (∀ n i U, |f n i U| ≤ B) →
      (arrayMeasure N).real {U |
        ∃ s t : ℕ, σ U ≤ s ∧ s ≤ t ∧ t ≤ σ U + T * L ∧
          ε * (L : ℝ) ≤ |∑ u ∈ Finset.Ico s t, weightedJump p m f u U|}
        ≤ Real.exp (-c * (L : ℝ)) := by
  let P := arrayMeasure N
  let F := Swarming.Enl.enlFilt (N := N) p m
  let A := 2 * (N : ℝ) * B
  have hN : (0 : ℝ) < N := by
    simpa only [Fintype.card_fin] using (show (0 : ℝ) < Fintype.card (Fin N) by
      exact_mod_cast Fintype.card_pos (α := Fin N))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  let d := ε ^ 2 / (4 * (T : ℝ) * A ^ 2)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hpoly := LocSumR1.eventually_poly_mul_exp_le
    (C := 2 * ((T : ℝ) + 1) ^ 2) (by positivity) hd 2
  have htop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), htop.eventually hpoly] with L hL hLp
  intro σ f hσ hf hm
  let Z := weightedJump p m f
  let Q (n : ℕ) (U : Array N) := ∑ u ∈ Finset.range n, Z u U
  have hterm (n : ℕ) (i : Fin N) :
      Measurable[F (n + 1)] (fun U => f n i U * ExcOcc.martIncr p m n i U) :=
    ((hf n i).mono (F.mono (Nat.le_succ n)) le_rfl).mul
      (ExcOcc.stronglyMeasurable_martIncr p m n i).measurable
  have habs (n : ℕ) (i : Fin N) (U : Array N) :
      |f n i U * ExcOcc.martIncr p m n i U| ≤ B * 2 := by
    rw [abs_mul]
    exact mul_le_mul (hm n i U) (ExcOcc.martIncr_abs_le hp₀ hp₁ m n i U) (abs_nonneg _) hB.le
  have hIterm (n : ℕ) (i : Fin N) :
      Integrable (fun U => f n i U * ExcOcc.martIncr p m n i U) P :=
    Integrable.of_bound ((hterm n i).mono (F.le _) le_rfl).aestronglyMeasurable (B * 2)
      (Filter.Eventually.of_forall (fun U => by simpa only [Real.norm_eq_abs] using habs n i U))
  have hM (n : ℕ) : Measurable[F (n + 1)] (Z n) :=
    Finset.measurable_sum _ (fun i _ => hterm n i)
  have hI (n : ℕ) : Integrable (Z n) P :=
    integrable_finsetSum _ (fun i _ => hIterm n i)
  have hzero (n : ℕ) : P[Z n | F n] =ᵐ[P] 0 := by
    have hh (i : Fin N) : P[(fun U => f n i U * ExcOcc.martIncr p m n i U) | F n] =ᵐ[P] 0 := by
      have hi : Integrable (ExcOcc.martIncr p m n i) P :=
        Integrable.of_bound (((ExcOcc.stronglyMeasurable_martIncr p m n i).measurable).mono
          (F.le _) le_rfl).aestronglyMeasurable 2
          (Filter.Eventually.of_forall (fun U => by
            simpa only [Real.norm_eq_abs] using ExcOcc.martIncr_abs_le hp₀ hp₁ m n i U))
      have he := condExp_mul_of_stronglyMeasurable_left (hf n i).stronglyMeasurable
        (hIterm n i) hi
      filter_upwards [he, ExcOcc.condExp_martIncr hp₀ hp₁ m n i] with U hU hV
      change P[f n i * ExcOcc.martIncr p m n i | Swarming.Enl.enlFilt p m n] U = 0
      rw [hU, Pi.mul_apply, hV, Pi.zero_apply, mul_zero]
    have he := condExp_finsetSum (m := F n) (μ := P) (s := (Finset.univ : Finset (Fin N)))
      (fun i _ => hIterm n i)
    rw [show Z n = ∑ i, (fun U => f n i U * ExcOcc.martIncr p m n i U) by
      ext U
      simp only [Z, weightedJump, Finset.sum_apply]]
    refine he.trans ?_
    filter_upwards [ae_all_iff.2 hh] with U hU
    simp only [Finset.sum_apply, hU, Pi.zero_apply, Finset.sum_const_zero]
  have hQm (n : ℕ) : StronglyMeasurable[F n] (Q n) :=
    (Finset.measurable_sum _ fun t ht => (hM t).mono
      (F.mono (Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp ht))) le_rfl).stronglyMeasurable
  have hQi (n : ℕ) : Integrable (Q n) P := integrable_finsetSum _ (fun t _ => hI t)
  have hincr (n : ℕ) : StoppedWindow.increments Q n = Z n := by
    ext U
    simp [StoppedWindow.increments_apply, Q, Finset.sum_range_succ]
  have hbound (n : ℕ) (U : Array N) : |Q (n + 1) U - Q n U| ≤ A := by
    change |StoppedWindow.increments Q n U| ≤ A
    rw [hincr]
    calc
      _ ≤ ∑ i : Fin N, |f n i U * ExcOcc.martIncr p m n i U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, B * 2 := Finset.sum_le_sum fun i _ => habs n i U
      _ = _ := by simp [A, mul_comm, mul_left_comm]
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hstp := StoppedWindow.measureReal_stoppedWindow_le
    (μ := P) (ℱ := F) (Q := Q) (σ := σ)
    hQm hQi (fun n => by rw [hincr]; exact hzero n) hA hbound hσ
    (Nat.mul_le_mul hT hL) (mul_pos hε hL₀)
  refine (measureReal_mono ?_).trans (hstp.trans ?_)
  · rintro U ⟨s, t, hs, hst, ht, hb⟩
    exact ClockLocMove.mem_stoppedWindow_of_pair (Q := Q) hs hst ht (by
      simpa only [Q, Finset.sum_Ico_eq_sub _ hst] using hb)
  · have he : (ε * (L : ℝ)) ^ 2 / (4 * ((T * L : ℕ) : ℝ) * A ^ 2) = d * (L : ℝ) := by
      push_cast
      dsimp only [d]
      field_simp
    have hlen : ((T * L : ℕ) : ℝ) + 1 ≤ ((T : ℝ) + 1) * L := by
      push_cast
      have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    calc
      _ ≤ 2 * (((T : ℝ) + 1) * L) ^ 2 * Real.exp (-d * (L : ℝ)) := by
        rw [neg_div, he, neg_mul]
        gcongr
      _ = 2 * ((T : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 * Real.exp (-d * (L : ℝ)) := by ring
      _ ≤ _ := hLp


-- Separate the countable-space measurability proof from the filtration.
private theorem measurable_minimumOccupationCoeff {N : ℕ}
    (a : ℝ) (J : Finset (Fin N)) (i : Fin N) :
    Measurable (fun x : Finset ℤ × (Fin N → ℤ) =>
      minimumOccupationCoeff a J x.1 x.2 i) := by
  exact measurable_of_countable _

-- Keep the composition proof polymorphic in the domain measurable space.
set_option maxHeartbeats 4000000 in
private theorem measurable_minimumOccupationCoeff_comp {N : ℕ} {Ω : Type*}
    {M : MeasurableSpace Ω} (a : ℝ) (J : Finset (Fin N)) (i : Fin N)
    (S : Ω → Finset ℤ) (X : Ω → Fin N → ℤ)
    (hS : Measurable[M] S) (hX : Measurable[M] X) :
    Measurable[M] (fun U => minimumOccupationCoeff a J (S U) (X U) i) := by
  letI : MeasurableSpace Ω := M
  have hp : Measurable[M] (fun U : Ω => (S U, X U)) := hS.prodMk hX
  have hc : Measurable (fun x : Finset ℤ × (Fin N → ℤ) =>
    minimumOccupationCoeff a J x.1 x.2 i) := measurable_minimumOccupationCoeff a J i
  intro A hA
  exact hp (hc hA)

set_option maxHeartbeats 2000000 in
theorem stopped_minimum_occupation_failure_le_exp
    {p : ℝ} (hp₀ : (1 : ℝ) / 2 < p) (hp₁ : p < 1) {m : ℕ} (hmN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
        ∀ (σ : Array N → ℕ) (J : Finset (Fin N)) (hJ : J.Nonempty)
          (S : Array N → Finset ℤ),
        (∀ t, MeasurableSet[Swarming.Enl.enlFilt p m t] {U | σ U ≤ t}) →
        (∀ t, Measurable[Swarming.Enl.enlFilt p m t]
          (fun U => if σ U ≤ t then S U else ∅)) →
        (arrayMeasure N).real {U |
          ∃ s t : ℕ, σ U ≤ s ∧ s ≤ t ∧ t ≤ σ U + T * L ∧
            (∀ u ∈ Finset.Ico s t,
              Xmin p m U J hJ u = RecordDefect.runMin (Xa p m U) u ∧
              0 ≤ Xmin p m U J hJ u) ∧
            C * ((S U).card : ℝ) + ε * (L : ℝ) <
              ∑ u ∈ Finset.Ico s t, (if Xmin p m U J hJ u ∈ S U then (1 : ℝ) else 0)}
          ≤ Real.exp (-c * (L : ℝ)) := by
  have hN := Fintype.card_pos (α := Fin N)
  rw [Fintype.card_fin] at hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a := 1 + (p - 1 / 2) / (N : ℝ)
  have ha : 1 < a := by
    have h := div_pos (show (0 : ℝ) < p - 1 / 2 by linarith) hNr
    dsimp only [a]
    linarith only [h]
  have ha₀ := zero_lt_one.trans ha
  have hinv := (inv_lt_one₀ ha₀).mpr ha
  let B := (a - a⁻¹) / 2 * (1 - a⁻¹)⁻¹
  have hB : 0 < B := mul_pos (div_pos (by linarith only [ha, hinv]) (by norm_num))
    (inv_pos.mpr (sub_pos.mpr hinv))
  let d := 1 - (a + a⁻¹) / 2 + (p - 1 / 2) / (N : ℝ) * (a - a⁻¹)
  have hd : 0 < d := minimumOccupation_tilt_drift_pos hp₀ hN
  let e := d / ((N : ℝ) + 1)
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨e⁻¹, inv_pos.mpr he, ?_⟩
  intro T hT ε hε
  obtain ⟨c, hc, hprob⟩ := stopped_weighted_jump_failure_le_exp (N := N) hp₀ hp₁ m T hT hB (mul_pos he hε)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hprob] with L hL
  intro σ J hJ S hσ hS
  let f (n : ℕ) (i : Fin N) (U : Array N) :=
    minimumOccupationCoeff a J (if σ U ≤ n then S U else ∅)
      (fun j => (trajectory p m U n).pos j) i
  have hf (n : ℕ) (i : Fin N) : Measurable[Swarming.Enl.enlFilt p m n] (f n i) := by
    have hX : Measurable[Swarming.Enl.enlFilt p m n]
        (fun U : Array N => fun j : Fin N => (trajectory p m U n).pos j) := by
      let _ : MeasurableSpace (Array N) := Swarming.Enl.enlFilt (N := N) p m n
      exact measurable_pi_lambda _ (fun j => Swarming.Enl.enl_pos_measurable p m n le_rfl j)
    exact measurable_minimumOccupationCoeff_comp (M := Swarming.Enl.enlFilt p m n) a J i
      (fun U => if σ U ≤ n then S U else ∅)
      (fun U j => (trajectory p m U n).pos j) (hS n) hX
  have hfB (n : ℕ) (i : Fin N) (U : Array N) : |f n i U| ≤ B :=
    abs_minimumOccupationCoeff_le ha J _ _ i
  refine (measureReal_mono ?_).trans (hL σ f hσ hf hfB)
  rintro U ⟨s, t, hs, hst, ht, hcond, hbad⟩
  let X (u : ℕ) (i : Fin N) := (trajectory p m U u).pos i
  let V (u : ℕ) := minimumOccupationTest a J (S U) (X u)
  have hstep (u : ℕ) (hu : u ∈ Finset.Ico s t) : V (u + 1) - V u ≤
      weightedJump p m f u U - e * (if Xmin p m U J hJ u ∈ S U then 1 else 0) := by
    obtain ⟨i, hi, hx⟩ := Finset.exists_mem_eq_inf' hJ (X u)
    change Xmin p m U J hJ u = X u i at hx
    have hm₀ : 0 ≤ X u i := hx ▸ (hcond u hu).2
    have hmi (j : Fin N) : X u i ≤ X u j :=
      (hx.symm.trans (hcond u hu).1).le.trans (RecordDefect.runMin_le (X := Xa p m U) u j)
    have hex := excited_of_isMin p m U u i hm₀ rfl hmi (show m ≤ N - 1 by omega)
    have hα (j : Fin N) : (1 : ℝ) / 2 ≤ SwarmCross.alphaFun p m u j U := by
      unfold SwarmCross.alphaFun currentAlpha rightProbability
      split <;> linarith
    have hαi : SwarmCross.alphaFun p m u i U = p := by
      unfold SwarmCross.alphaFun currentAlpha rightProbability
      exact if_pos hex
    have hjump (j : Fin N) : X (u + 1) j = X u j + 1 ∨ X (u + 1) j = X u j - 1 := by
      rcases ExcOcc.traj_step p m U j u with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [hx]
    have hsu : σ U ≤ u := hs.trans (Finset.mem_Ico.mp hu).1
    simpa only [weightedJump, f, if_pos hsu, V, X, ExcOcc.martIncr, Swarming.Increment.inc, e, d] using
      (minimumOccupationTest_sub_le ha hp₀.le hi (S U) (fun j _ => hmi j) hjump hα hαi hd.le)
  have hsum := Finset.sum_le_sum (s := Finset.Ico s t) hstep
  rw [Finset.sum_Ico_sub V hst, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hVs : V s ≤ ((S U).card : ℝ) := (minimumOccupationTest_bounds ha₀ J (S U) (X s)).2
  have hVt : 0 ≤ V t := (minimumOccupationTest_bounds ha₀ J (S U) (X t)).1
  have hscale := mul_lt_mul_of_pos_left hbad he
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul, ← mul_assoc] at hscale
  refine ⟨s, t, hs, hst, ht, ?_⟩
  exact (by linarith only [hsum, hVs, hVt, hscale] :
    e * ε * (L : ℝ) ≤ ∑ u ∈ Finset.Ico s t, weightedJump p m f u U).trans (le_abs_self _)


end StoppedOccupation


section GroupFiltration

open ProbabilityTheory Swarming Swarming.Model Swarming.Trajectory Swarming.Enl
open Swarming.StepCross Swarming.Transition SwarmCross

variable {N : ℕ}

-- The sigma algebra generated by any specified subset of the array.
noncomputable def readMeas (A : Set (Fin N × ℤ × ℕ)) : MeasurableSpace (Array N) :=
  ⨆ c ∈ A, MeasurableSpace.comap (fun U : Array N => U c) (inferInstance : MeasurableSpace ℝ)

theorem readMeas_le (A : Set (Fin N × ℤ × ℕ)) :
    readMeas A ≤ (inferInstance : MeasurableSpace (Array N)) := by
  unfold readMeas
  exact iSup_le fun c => iSup_le fun _ => (measurable_pi_apply c).comap_le

theorem comap_le_readMeas (A : Set (Fin N × ℤ × ℕ)) (c : Fin N × ℤ × ℕ) (hc : c ∈ A) :
    MeasurableSpace.comap (fun U : Array N => U c) (inferInstance : MeasurableSpace ℝ) ≤ readMeas A := by
  unfold readMeas
  refine le_iSup_of_le c ?_
  exact le_iSup (fun _ : c ∈ A => MeasurableSpace.comap (fun U : Array N => U c)
    (inferInstance : MeasurableSpace ℝ)) hc

theorem readMeas_mono {A B : Set (Fin N × ℤ × ℕ)} (h : A ⊆ B) :
    readMeas A ≤ readMeas B := by
  unfold readMeas
  exact iSup_le fun c => iSup_le fun hc => comap_le_readMeas B c (h hc)

theorem cylAt_le_readMeas (S : Finset (Fin N × ℤ × ℕ))
    (A : Set (Fin N × ℤ × ℕ)) (h : (S : Set _) ⊆ A) :
    cylAt S ≤ readMeas A := by
  rw [cylAt, MeasurableSpace.comap_process_pi]
  exact iSup_le fun c => comap_le_readMeas A c.1 (h c.2)

def outsideReads (J : Finset (Fin N)) : Set (Fin N × ℤ × ℕ) :=
  {c | c.1 ∉ J}

def groupReads (J : Finset (Fin N)) (n : ℕ) (γ : Pref N n) :
    Set (Fin N × ℤ × ℕ) := (prefRead n γ : Set _) ∪ outsideReads J

noncomputable def groupFilt (J : Finset (Fin N)) (p : ℝ) (m : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Array N)) where
  seq n := enlFilt p m n ⊔ readMeas (outsideReads J)
  mono' := fun a b h => sup_le_sup_right ((enlFilt p m).mono h) _
  le' := fun n => sup_le ((enlFilt p m).le n) (readMeas_le _)

noncomputable def groupPieceMeas (J : Finset (Fin N)) (p : ℝ) (m : ℕ) (n : ℕ) : MeasurableSpace (Array N) where
  MeasurableSet' G := ∀ γ : Pref N n, ∃ B : Set (Array N),
    MeasurableSet[readMeas (groupReads J n γ)] B ∧ prefAgree p m γ ∩ G = prefAgree p m γ ∩ B
  measurableSet_empty := by
    intro γ
    exact ⟨∅, (readMeas (groupReads J n γ)).measurableSet_empty, by simp⟩
  measurableSet_compl := by
    intro G hG γ
    obtain ⟨B, hB, hEq⟩ := hG γ
    refine ⟨Bᶜ, (readMeas (groupReads J n γ)).measurableSet_compl _ hB, ?_⟩
    have hstep : prefAgree p m γ ∩ Gᶜ = prefAgree p m γ ∩ (prefAgree p m γ ∩ G)ᶜ := by
      ext U
      simp only [Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hc => h2 hc.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hg => h2 ⟨h1, hg⟩⟩
    have hgoal : prefAgree p m γ ∩ (prefAgree p m γ ∩ B)ᶜ = prefAgree p m γ ∩ Bᶜ := by
      ext U
      simp only [Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hb => h2 ⟨h1, hb⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hc => h2 hc.2⟩
    rw [hstep, hEq, hgoal]
  measurableSet_iUnion := by
    intro G hG γ
    choose B hB hEq using fun i => hG i γ
    exact ⟨⋃ i, B i, (readMeas (groupReads J n γ)).measurableSet_iUnion B hB, by
      rw [Set.inter_iUnion, Set.inter_iUnion]
      congr 1
      funext i
      exact hEq i⟩


theorem groupFilt_le_piece (J : Finset (Fin N)) (p : ℝ) (m n : ℕ) :
    groupFilt J p m n ≤ groupPieceMeas J p m n := by
  apply sup_le
  · intro G hG γ
    obtain ⟨B,hB,hEq⟩ := hG γ
    exact ⟨B, cylAt_le_readMeas _ _ Set.subset_union_left _ hB,hEq⟩
  · intro G hG γ
    exact ⟨G,readMeas_mono (show outsideReads J ⊆ groupReads J n γ from Set.subset_union_right) _ hG,rfl⟩

-- The fresh uniform of a walker in J is independent of all previously
-- revealed variables and all uniforms of walkers outside J.
theorem group_measure_right_piece (J : Finset (Fin N)) (p : ℝ)
    (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {m n : ℕ} (γ : Pref N n) {B : Set (Array N)}
    (hB : MeasurableSet[readMeas (groupReads J n γ)] B)
    (i : Fin N) (hi : i ∈ J) :
    arrayMeasure N (prefAgree p m γ ∩ B ∩ StepCross.stepUp p m n i) =
      ENNReal.ofReal (alphaOf p m n γ i) * arrayMeasure N (prefAgree p m γ ∩ B) := by
  classical
  let c := fr n γ i
  have hc : c ∉ groupReads J n γ := by
    intro h
    rcases h with h | h
    · exact fr_notMem_prefRead n γ i h
    · exact h hi
  have hpre : MeasurableSet[cylAt (prefRead n γ)] (prefAgree p m γ) := by
    exact MeasurableSpace.measurableSet_comap.2
      ⟨_,measurableSet_prefRead_preimage p m γ,(prefAgree_preimage p m γ).symm⟩
  have hA : MeasurableSet[readMeas (groupReads J n γ)] (prefAgree p m γ ∩ B) :=
    (cylAt_le_readMeas _ _ Set.subset_union_left _ hpre).inter hB
  have hdisj : Disjoint (groupReads J n γ) ({c} : Set (Fin N × ℤ × ℕ)) := by
    exact Set.disjoint_left.mpr (by intro z hz hz'; rw [Set.mem_singleton_iff.mp hz'] at hz; exact hc hz)
  have hind : Indep (readMeas (groupReads J n γ))
      (readMeas ({c} : Set (Fin N × ℤ × ℕ))) (arrayMeasure N) :=
    indep_iSup_of_disjoint (fun z => (measurable_pi_apply z).comap_le)
      (array_independent N).iIndep hdisj
  let I := Set.Iic (alphaOf p m n γ i)
  have hI : MeasurableSet[readMeas ({c} : Set (Fin N × ℤ × ℕ))]
      ((fun U : Array N => U c) ⁻¹' I) := by
    apply comap_le_readMeas {c} c (Set.mem_singleton c) _
    exact MeasurableSpace.measurableSet_comap.2 ⟨I,measurableSet_Iic,rfl⟩
  have hEq : prefAgree p m γ ∩ B ∩ StepCross.stepUp p m n i =
      (prefAgree p m γ ∩ B) ∩ ((fun U : Array N => U c) ⁻¹' I) := by
    ext U
    constructor
    · rintro ⟨h,hU⟩
      exact ⟨h,(rightJump_iff_on_prefix p m h.1 i).mp hU⟩
    · rintro ⟨h,hU⟩
      exact ⟨h,(rightJump_iff_on_prefix p m h.1 i).mpr hU⟩
  rw [hEq, (Indep_iff _ _ _).mp hind _ _ hA hI,
    arrayMeasure_preimage_set N c I measurableSet_Iic, mul_comm]
  congr 1
  exact uniform01_Iic (by linarith [le_alphaOf p m γ i hp0.le])
    (alphaOf_lt_one p m γ i hp0.le hp1)

theorem group_setIntegral_stepUp (J : Finset (Fin N)) (p : ℝ) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {m : ℕ} {n : ℕ} {G : Set (Array N)} (hG : MeasurableSet[groupFilt J p m n] G) (i : Fin N) (hi : i ∈ J) :
    (arrayMeasure N).real (G ∩ StepCross.stepUp p m n i) =
      ∫ U in G, alphaFun p m n i U ∂(arrayMeasure N) := by
  classical
  have hprob : IsProbabilityMeasure (arrayMeasure N) := arrayMeasure_isProbabilityMeasure N
  have hGn : MeasurableSet[groupPieceMeas J p m n] G := groupFilt_le_piece J p m n _ hG
  choose B hB hEq using hGn
  have hbase : ∀ γ : Pref N n, MeasurableSet (prefAgree p m γ ∩ B γ) := by
    intro γ
    exact (measurableSet_prefAgree_ambient p m γ).inter (readMeas_le _ _ (hB γ))
  have hGunion : G = ⋃ γ : Pref N n, prefAgree p m γ ∩ B γ := by
    ext U
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨prefOf p m n U, prefAgree_prefOf U, ?_⟩
      have hh : U ∈ prefAgree p m (prefOf p m n U) ∩ G := ⟨prefAgree_prefOf U, h⟩
      rw [hEq (prefOf p m n U)] at hh
      exact hh.2
    · rintro ⟨γ, h1, h2⟩
      have hh : U ∈ prefAgree p m γ ∩ G := by rw [hEq γ]; exact ⟨h1, h2⟩
      exact hh.2
  have hdisj : Pairwise (fun γ γ' : Pref N n =>
      Disjoint (prefAgree p m γ ∩ B γ) (prefAgree p m γ' ∩ B γ')) := by
    intro γ γ' hne
    rw [Set.disjoint_left]
    rintro U ⟨h1, -⟩ ⟨h2, -⟩
    exact hne (by funext t; rw [← h1 t, ← h2 t])
  have hdisjStep : Pairwise (fun γ γ' : Pref N n =>
      Disjoint ((prefAgree p m γ ∩ B γ) ∩ StepCross.stepUp p m n i)
        ((prefAgree p m γ' ∩ B γ') ∩ StepCross.stepUp p m n i)) := by
    intro γ γ' hne
    exact (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hstep_measure : ∀ γ : Pref N n,
      arrayMeasure N ((prefAgree p m γ ∩ B γ) ∩ StepCross.stepUp p m n i) =
        arrayMeasure N (prefAgree p m γ ∩ B γ) * ENNReal.ofReal (alphaOf p m n γ i) := by
    intro γ
    have h := group_measure_right_piece J (m := m) p hp0 hp1 γ (hB γ) i hi
    rw [mul_comm]
    exact h
  have hlhs : arrayMeasure N (G ∩ StepCross.stepUp p m n i) =
      ∑' γ : Pref N n, arrayMeasure N (prefAgree p m γ ∩ B γ) *
        ENNReal.ofReal (alphaOf p m n γ i) := by
    have hunion : G ∩ StepCross.stepUp p m n i =
        ⋃ γ : Pref N n, (prefAgree p m γ ∩ B γ) ∩ StepCross.stepUp p m n i := by
      conv_lhs => rw [hGunion]
      rw [Set.iUnion_inter]
    rw [hunion, measure_iUnion hdisjStep (fun γ =>
      (hbase γ).inter (StepCross.measurable_stepUp p m n i))]
    exact tsum_congr hstep_measure
  have hrhs : ∫⁻ U in G, ENNReal.ofReal (alphaFun p m n i U) ∂(arrayMeasure N) =
      ∑' γ : Pref N n, arrayMeasure N (prefAgree p m γ ∩ B γ) *
        ENNReal.ofReal (alphaOf p m n γ i) := by
    rw [hGunion, lintegral_iUnion hbase hdisj]
    refine tsum_congr fun γ => ?_
    rw [setLIntegral_congr_fun (hbase γ) (fun U hU =>
      by rw [alphaFun_eq_alphaOf_on_prefix p m hU.1 i])]
    rw [setLIntegral_const, mul_comm]
  have hmain : arrayMeasure N (G ∩ StepCross.stepUp p m n i) =
      ∫⁻ U in G, ENNReal.ofReal (alphaFun p m n i U) ∂(arrayMeasure N) := by
    rw [hlhs, hrhs]
  have hαmeas : Measurable (alphaFun (N := N) p m n i) :=
    fun s hs => (enlFilt p m).le n _ (measurable_alphaFun_enl p m n i hs)
  have hG0 : MeasurableSet G := (groupFilt J p m).le n G hG
  have hnn : ∀ U, 0 ≤ alphaFun p m n i U := fun U =>
    (alphaFun_mem_Icc hp0 hp1 m n i U).1
  have hle1 : ∀ U, alphaFun p m n i U ≤ 1 := fun U =>
    (alphaFun_mem_Icc hp0 hp1 m n i U).2
  have hInt : Integrable (G.indicator (alphaFun p m n i)) (arrayMeasure N) := by
    refine Integrable.of_bound ((hαmeas.indicator hG0).aestronglyMeasurable) 1 ?_
    filter_upwards with U
    by_cases hU : U ∈ G
    · rw [Set.indicator_of_mem hU, Real.norm_eq_abs, abs_of_nonneg (hnn U)]
      exact hle1 U
    · rw [Set.indicator_of_notMem hU]
      simp
  have hofreal : ENNReal.ofReal (∫ U in G, alphaFun p m n i U ∂(arrayMeasure N)) =
      ∫⁻ U in G, ENNReal.ofReal (alphaFun p m n i U) ∂(arrayMeasure N) := by
    rw [← integral_indicator hG0]
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun U => by
      by_cases hU : U ∈ G
      · rw [Set.indicator_of_mem hU]; exact hnn U
      · rw [Set.indicator_of_notMem hU]; exact le_rfl)]
    rw [← lintegral_indicator hG0 (fun U => ENNReal.ofReal (alphaFun p m n i U))]
    refine lintegral_congr fun U => ?_
    by_cases hU : U ∈ G
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]
      simp
  have hreal : ENNReal.ofReal ((arrayMeasure N).real (G ∩ StepCross.stepUp p m n i)) =
      ENNReal.ofReal (∫ U in G, alphaFun p m n i U ∂(arrayMeasure N)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (arrayMeasure N) _), hofreal]
    exact hmain
  have hnonneg : 0 ≤ ∫ U in G, alphaFun p m n i U ∂(arrayMeasure N) := integral_nonneg hnn
  calc (arrayMeasure N).real (G ∩ StepCross.stepUp p m n i)
      = (ENNReal.ofReal ((arrayMeasure N).real (G ∩ StepCross.stepUp p m n i))).toReal :=
        (ENNReal.toReal_ofReal measureReal_nonneg).symm
    _ = (ENNReal.ofReal (∫ U in G, alphaFun p m n i U ∂(arrayMeasure N))).toReal := by
        rw [hreal]
    _ = ∫ U in G, alphaFun p m n i U ∂(arrayMeasure N) := ENNReal.toReal_ofReal hnonneg

theorem group_condExp_stepUp (J : Finset (Fin N)) (p : ℝ) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {m : ℕ} {n : ℕ} (i : Fin N) (hi : i ∈ J) :
    (arrayMeasure N)[stepUpInd p m n i | groupFilt J p m n] =ᵐ[arrayMeasure N] alphaFun p m n i := by
  classical
  have hprob : IsProbabilityMeasure (arrayMeasure N) := arrayMeasure_isProbabilityMeasure N
  have hle : groupFilt J p m n ≤ (inferInstance : MeasurableSpace (Array N)) := (groupFilt J p m).le n
  have hsig : SigmaFinite ((arrayMeasure N).trim hle) := inferInstance
  have hαmeas : Measurable[groupFilt J p m n] (alphaFun p m n i) := (measurable_alphaFun_enl p m n i).mono (le_sup_left : enlFilt p m n ≤ groupFilt J p m n) le_rfl
  have hα_ae : AEStronglyMeasurable[groupFilt J p m n] (alphaFun p m n i) (arrayMeasure N) :=
    hαmeas.aestronglyMeasurable
  have hstep : MeasurableSet (StepCross.stepUp p m n i) := StepCross.measurable_stepUp p m n i
  have hind_int : Integrable (stepUpInd p m n i) (arrayMeasure N) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((measurable_const : Measurable fun _ : Array N => (1 : ℝ)).indicator hstep).aestronglyMeasurable) ?_
    filter_upwards with U
    by_cases hU : U ∈ StepCross.stepUp p m n i
    · rw [stepUpInd, Set.indicator_of_mem hU, Real.norm_eq_abs, abs_one]
    · rw [stepUpInd, Set.indicator_of_notMem hU]
      simp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hind_int ?_ ?_ hα_ae).symm
  · intro s hs hfin
    have hα_amb : Measurable (alphaFun (N := N) p m n i) :=
      fun t ht => hle _ (hαmeas ht)
    exact ((integrable_const (1 : ℝ)).mono' hα_amb.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((alphaFun_mem_Icc hp0 hp1 m n i U).1)]
        exact (alphaFun_mem_Icc hp0 hp1 m n i U).2)).integrableOn
  · intro s hs hfin
    have hs' : MeasurableSet s := hle s hs
    have h1 : ∫ U in s, stepUpInd (N := N) p m n i U ∂(arrayMeasure N) =
        (arrayMeasure N).real (s ∩ StepCross.stepUp p m n i) := by
      rw [← integral_indicator (μ := arrayMeasure N) hs' (f := stepUpInd (N := N) p m n i)]
      have hcongr : ∫ U, s.indicator (stepUpInd (N := N) p m n i) U ∂(arrayMeasure N) =
          ∫ U, (s ∩ StepCross.stepUp p m n i).indicator (fun _ => (1 : ℝ)) U ∂(arrayMeasure N) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        by_cases hU : U ∈ s
        · rw [Set.indicator_of_mem hU]
          by_cases h2 : U ∈ StepCross.stepUp p m n i
          · rw [stepUpInd, Set.indicator_of_mem h2,
              Set.indicator_of_mem (Set.mem_inter hU h2)]
          · rw [stepUpInd, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (fun h => h2 h.2)]
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h => hU h.1)]
      rw [hcongr]
      exact integral_indicator_one (μ := arrayMeasure N) (hs'.inter hstep)
    rw [h1]
    exact (group_setIntegral_stepUp J p hp0 hp1 hs i hi).symm

theorem group_condExp_stepDown (J : Finset (Fin N)) (p : ℝ) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {m : ℕ} {n : ℕ} (i : Fin N) (hi : i ∈ J) :
    (arrayMeasure N)[stepDownInd p m n i | groupFilt J p m n] =ᵐ[arrayMeasure N]
      fun U => 1 - alphaFun p m n i U := by
  classical
  haveI hprob : IsProbabilityMeasure (arrayMeasure N) := arrayMeasure_isProbabilityMeasure N
  have hle : groupFilt J p m n ≤ (inferInstance : MeasurableSpace (Array N)) := (groupFilt J p m).le n
  haveI hsig : SigmaFinite ((arrayMeasure N).trim hle) := inferInstance
  have hpt : stepDownInd p m n i =ᵐ[arrayMeasure N]
      ((fun _ : Array N => (1 : ℝ)) - stepUpInd p m n i) :=
    Filter.Eventually.of_forall fun U => stepDownInd_eq_one_sub p m n i U
  have hsub := condExp_sub (μ := arrayMeasure N) (m := groupFilt J p m n)
    (f := fun _ : Array N => (1 : ℝ)) (g := stepUpInd (N := N) p m n i)
    (integrable_const (1 : ℝ)) (integrable_stepUpInd p m n i)
  have hconst := condExp_const (μ := arrayMeasure N) (m := groupFilt J p m n) hle (1 : ℝ)
  have hone : (arrayMeasure N)[stepUpInd p m n i | groupFilt J p m n] =ᵐ[arrayMeasure N]
      alphaFun p m n i := group_condExp_stepUp J p hp0 hp1 i hi
  calc (arrayMeasure N)[stepDownInd p m n i | groupFilt J p m n]
      =ᵐ[arrayMeasure N] (arrayMeasure N)[((fun _ : Array N => (1 : ℝ)) - stepUpInd p m n i) |
            groupFilt J p m n] := condExp_congr_ae hpt
    _ =ᵐ[arrayMeasure N] ((arrayMeasure N)[(fun _ : Array N => (1 : ℝ)) | groupFilt J p m n] -
          (arrayMeasure N)[stepUpInd p m n i | groupFilt J p m n]) := hsub
    _ =ᵐ[arrayMeasure N] ((fun _ : Array N => (1 : ℝ)) - alphaFun p m n i) :=
        (Filter.EventuallyEq.of_eq hconst).sub hone
    _ =ᵐ[arrayMeasure N] (fun U => 1 - alphaFun p m n i U) := Filter.EventuallyEq.of_eq rfl


theorem group_condExp_inc (J : Finset (Fin N)) (p : ℝ) (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {m : ℕ} {n : ℕ} (i : Fin N) (hi : i ∈ J) :
    (arrayMeasure N)[(fun U => ((trajectory p m U (n + 1)).pos i -
        (trajectory p m U n).pos i : ℝ)) | groupFilt J p m n] =ᵐ[arrayMeasure N]
      fun U => 2 * alphaFun p m n i U - 1 := by
  classical
  have hpt : (fun U => ((trajectory p m U (n + 1)).pos i -
      (trajectory p m U n).pos i : ℝ)) =ᵐ[arrayMeasure N]
      (fun U => stepUpInd p m n i U - stepDownInd p m n i U) :=
    Filter.Eventually.of_forall fun U => inc_eq_ind p m n i U
  have hsub := condExp_sub (μ := arrayMeasure N) (m := groupFilt J p m n)
    (f := stepUpInd (N := N) p m n i) (g := stepDownInd (N := N) p m n i)
    (integrable_stepUpInd p m n i) (integrable_stepDownInd p m n i)
  have hone : (arrayMeasure N)[stepUpInd p m n i | groupFilt J p m n] =ᵐ[arrayMeasure N]
      alphaFun p m n i := group_condExp_stepUp J p hp0 hp1 i hi
  have hdown : (arrayMeasure N)[stepDownInd p m n i | groupFilt J p m n] =ᵐ[arrayMeasure N]
      (fun U => 1 - alphaFun p m n i U) := group_condExp_stepDown J p hp0 hp1 i hi
  calc (arrayMeasure N)[(fun U => ((trajectory p m U (n + 1)).pos i -
        (trajectory p m U n).pos i : ℝ)) | groupFilt J p m n]
      =ᵐ[arrayMeasure N] (arrayMeasure N)[(fun U => stepUpInd p m n i U - stepDownInd p m n i U) |
        groupFilt J p m n] := condExp_congr_ae hpt
    _
      =ᵐ[arrayMeasure N] ((arrayMeasure N)[stepUpInd p m n i | groupFilt J p m n] -
          (arrayMeasure N)[stepDownInd p m n i | groupFilt J p m n]) := hsub
    _ =ᵐ[arrayMeasure N] (alphaFun p m n i - fun U => 1 - alphaFun p m n i U) := hone.sub hdown
    _ =ᵐ[arrayMeasure N] (fun U => 2 * alphaFun p m n i U - 1) :=
        Filter.EventuallyEq.of_eq (by
          funext U
          show alphaFun p m n i U - (1 - alphaFun p m n i U) =
            2 * alphaFun p m n i U - 1
          ring)


theorem group_condExp_martIncr [Nonempty (Fin N)] (J : Finset (Fin N)) {p : ℝ} (hp0 : (1 : ℝ) / 2 < p) (hp1 : p < 1)
    (m n : ℕ) (i : Fin N) (hi : i ∈ J) :
    (arrayMeasure N)[ExcOcc.martIncr p m n i | groupFilt J p m n] =ᵐ[arrayMeasure N] 0 := by
  classical
  haveI : IsProbabilityMeasure (arrayMeasure N) := arrayMeasure_isProbabilityMeasure N
  have hαint := ExcOcc.integrable_alphaFun (N := N) hp0 hp1 m n i
  have hconst1 : Integrable (fun _ : Array N => (1 : ℝ)) (arrayMeasure N) :=
    integrable_const _
  have hgint : Integrable (fun U : Array N => 2 * SwarmCross.alphaFun p m n i U - 1)
      (arrayMeasure N) := (hαint.const_mul 2).sub hconst1
  have hincint : Integrable (Increment.inc p m n i) (arrayMeasure N) :=
    (ExcOcc.integrable_pos_cast p m (n + 1) (n + 1) (le_refl _) i).sub
      (ExcOcc.integrable_pos_cast p m (n + 1) n (by omega) i)
  have hinc0 := group_condExp_inc (N := N) J p hp0 hp1 (m := m) (n := n) i hi
  have hinc : (arrayMeasure N)[Increment.inc p m n i | groupFilt J p m n] =ᵐ[arrayMeasure N]
      (fun U : Array N => 2 * SwarmCross.alphaFun p m n i U - 1) := hinc0
  have hgm : StronglyMeasurable[groupFilt J p m n]
      (fun U : Array N => 2 * SwarmCross.alphaFun p m n i U - 1) :=
    ((((Enl.measurable_alphaFun_enl p m n i).mono (le_sup_left : Enl.enlFilt p m n ≤ groupFilt J p m n) le_rfl).const_mul 2).sub measurable_const).stronglyMeasurable
  have hg := condExp_of_stronglyMeasurable ((groupFilt J p m).le n) hgm hgint
  have hsub := condExp_sub hincint hgint (groupFilt J p m n)
  have hfun : ExcOcc.martIncr p m n i = (fun U : Array N => Increment.inc p m n i U) -
      (fun U : Array N => 2 * SwarmCross.alphaFun p m n i U - 1) := rfl
  rw [hfun]
  filter_upwards [hsub, hinc] with U h1 h2
  rw [h1, Pi.sub_apply, h2, hg]
  simp


section GroupOccupation
open Finset SwarmRecordMeas.Actual PaperBlock Loccoord
variable [Nonempty (Fin N)]

theorem group_stopped_weighted_jump_failure_le_exp
    {p : ℝ} (hp₀ : (1 : ℝ) / 2 < p) (hp₁ : p < 1) (m T : ℕ) (hT : 1 ≤ T)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ (J : Finset (Fin N)) (σ : Array N → ℕ∞) (f : ℕ → Fin N → Array N → ℝ),
      (∀ t : ℕ, MeasurableSet[groupFilt J p m t] {U | σ U = (t : ℕ∞)}) →
      arrayMeasure N {U | σ U = ⊤} = 0 →
      (∀ n i U, i ∉ J → f n i U = 0) →
      (∀ n i, Measurable[groupFilt J p m n] (f n i)) →
      (∀ n i U, |f n i U| ≤ B) →
      (arrayMeasure N).real {U |
        ∃ s t : ℕ, (σ U).toNat ≤ s ∧ s ≤ t ∧ t ≤ (σ U).toNat + T * L ∧
          ε * (L : ℝ) ≤ |∑ u ∈ Finset.Ico s t, weightedJump p m f u U|}
        ≤ Real.exp (-c * (L : ℝ)) := by
  let P := arrayMeasure N
  let A := 2 * (N : ℝ) * B
  have hN : (0 : ℝ) < N := by
    simpa only [Fintype.card_fin] using (show (0 : ℝ) < Fintype.card (Fin N) by
      exact_mod_cast Fintype.card_pos (α := Fin N))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  let d := ε ^ 2 / (4 * (T : ℝ) * A ^ 2)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hpoly := LocSumR1.eventually_poly_mul_exp_le
    (C := 2 * ((T : ℝ) + 1) ^ 2) (by positivity) hd 2
  have htop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), htop.eventually hpoly] with L hL hLp
  intro J σ f hσ hσtop hfzero hf hm
  let F := groupFilt J p m
  let Z := weightedJump p m f
  let Q (n : ℕ) (U : Array N) := ∑ u ∈ Finset.range n, Z u U
  have hterm (n : ℕ) (i : Fin N) :
      Measurable[F (n + 1)] (fun U => f n i U * ExcOcc.martIncr p m n i U) :=
    ((hf n i).mono (F.mono (Nat.le_succ n)) le_rfl).mul
      ((ExcOcc.stronglyMeasurable_martIncr p m n i).measurable.mono
        (le_sup_left : Swarming.Enl.enlFilt p m (n+1) ≤ F (n+1)) le_rfl)
  have habs (n : ℕ) (i : Fin N) (U : Array N) :
      |f n i U * ExcOcc.martIncr p m n i U| ≤ B * 2 := by
    rw [abs_mul]
    exact mul_le_mul (hm n i U) (ExcOcc.martIncr_abs_le hp₀ hp₁ m n i U) (abs_nonneg _) hB.le
  have hIterm (n : ℕ) (i : Fin N) :
      Integrable (fun U => f n i U * ExcOcc.martIncr p m n i U) P :=
    Integrable.of_bound ((hterm n i).mono (F.le _) le_rfl).aestronglyMeasurable (B * 2)
      (Filter.Eventually.of_forall (fun U => by simpa only [Real.norm_eq_abs] using habs n i U))
  have hM (n : ℕ) : Measurable[F (n + 1)] (Z n) :=
    Finset.measurable_sum _ (fun i _ => hterm n i)
  have hI (n : ℕ) : Integrable (Z n) P :=
    integrable_finsetSum _ (fun i _ => hIterm n i)
  have hzero (n : ℕ) : P[Z n | F n] =ᵐ[P] 0 := by
    have hh (i : Fin N) : P[(fun U => f n i U * ExcOcc.martIncr p m n i U) | F n] =ᵐ[P] 0 := by
      by_cases hiJ : i ∈ J
      · have hi : Integrable (ExcOcc.martIncr p m n i) P :=
          Integrable.of_bound (((ExcOcc.stronglyMeasurable_martIncr p m n i).measurable).mono
            ((Swarming.Enl.enlFilt (N := N) p m).le _) le_rfl).aestronglyMeasurable 2
            (Filter.Eventually.of_forall (fun U => by
              simpa only [Real.norm_eq_abs] using ExcOcc.martIncr_abs_le hp₀ hp₁ m n i U))
        have he := condExp_mul_of_stronglyMeasurable_left (hf n i).stronglyMeasurable
          (hIterm n i) hi
        filter_upwards [he, group_condExp_martIncr J hp₀ hp₁ m n i hiJ] with U hU hV
        change P[f n i * ExcOcc.martIncr p m n i | F n] U = 0
        rw [hU, Pi.mul_apply, hV, Pi.zero_apply, mul_zero]
      · have he : (fun U => f n i U * ExcOcc.martIncr p m n i U) = (0 : Array N → ℝ) := by
          funext U
          simp [hfzero n i U hiJ]
        rw [he, condExp_zero]
    have he := condExp_finsetSum (m := F n) (μ := P) (s := (Finset.univ : Finset (Fin N)))
      (fun i _ => hIterm n i)
    rw [show Z n = ∑ i, (fun U => f n i U * ExcOcc.martIncr p m n i U) by
      ext U
      simp only [Z, weightedJump, Finset.sum_apply]]
    refine he.trans ?_
    filter_upwards [ae_all_iff.2 hh] with U hU
    simp only [Finset.sum_apply, hU, Pi.zero_apply, Finset.sum_const_zero]
  have hQm (n : ℕ) : StronglyMeasurable[F n] (Q n) :=
    (Finset.measurable_sum _ fun t ht => (hM t).mono
      (F.mono (Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp ht))) le_rfl).stronglyMeasurable
  have hQi (n : ℕ) : Integrable (Q n) P := integrable_finsetSum _ (fun t _ => hI t)
  have hincr (n : ℕ) : StoppedWindow.increments Q n = Z n := by
    ext U
    simp [StoppedWindow.increments_apply, Q, Finset.sum_range_succ]
  have hbound (n : ℕ) (U : Array N) : |Q (n + 1) U - Q n U| ≤ A := by
    change |StoppedWindow.increments Q n U| ≤ A
    rw [hincr]
    calc
      _ ≤ ∑ i : Fin N, |f n i U * ExcOcc.martIncr p m n i U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, B * 2 := Finset.sum_le_sum fun i _ => habs n i U
      _ = _ := by simp [A, mul_comm, mul_left_comm]
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hstp := StoppedWindow.measureReal_stoppedWindow_le_of_enat
    (μ := P) (ℱ := F) (Q := Q) (τ := σ)
    hQm hQi (fun n => by rw [hincr]; exact hzero n) hA hbound hσ hσtop
    (Nat.mul_le_mul hT hL) (mul_pos hε hL₀)
  refine (measureReal_mono ?_).trans (hstp.trans ?_)
  · rintro U ⟨s, t, hs, hst, ht, hb⟩
    exact ClockLocMove.mem_stoppedWindow_of_pair (Q := Q) hs hst ht (by
      simpa only [Q, Finset.sum_Ico_eq_sub _ hst] using hb)
  · have he : (ε * (L : ℝ)) ^ 2 / (4 * ((T * L : ℕ) : ℝ) * A ^ 2) = d * (L : ℝ) := by
      push_cast
      dsimp only [d]
      field_simp
    have hlen : ((T * L : ℕ) : ℝ) + 1 ≤ ((T : ℝ) + 1) * L := by
      push_cast
      have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    calc
      _ ≤ 2 * (((T : ℝ) + 1) * L) ^ 2 * Real.exp (-d * (L : ℝ)) := by
        rw [neg_div, he, neg_mul]
        gcongr
      _ = 2 * ((T : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 * Real.exp (-d * (L : ℝ)) := by ring
      _ ≤ _ := hLp



set_option maxHeartbeats 2000000 in
theorem outside_minimum_occupation_failure_le_exp
    {p : ℝ} (hp₀ : (1 : ℝ) / 2 < p) (hp₁ : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m < N → ∀ T : ℕ, 1 ≤ T → ∀ {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
        ∀ (σ : Array N → ℕ∞) (J : Finset (Fin N)) (hJ : J.Nonempty)
          (S : Array N → Finset ℤ),
        (∀ t : ℕ, MeasurableSet[Swarming.Enl.enlFilt p m t] {U | σ U = (t : ℕ∞)}) →
        arrayMeasure N {U | σ U = ⊤} = 0 →
        Measurable[readMeas (outsideReads J)] S →
        (arrayMeasure N).real {U |
          ∃ s t : ℕ, (σ U).toNat ≤ s ∧ s ≤ t ∧ t ≤ (σ U).toNat + T * L ∧
            (∀ u ∈ Finset.Ico s t,
              Xmin p m U J hJ u = RecordDefect.runMin (Xa p m U) u ∧
              0 ≤ Xmin p m U J hJ u) ∧
            C * ((S U).card : ℝ) + ε * (L : ℝ) <
              ∑ u ∈ Finset.Ico s t, (if Xmin p m U J hJ u ∈ S U then (1 : ℝ) else 0)}
          ≤ Real.exp (-c * (L : ℝ)) := by
  have hN := Fintype.card_pos (α := Fin N)
  rw [Fintype.card_fin] at hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a := 1 + (p - 1 / 2) / (N : ℝ)
  have ha : 1 < a := by
    have h := div_pos (show (0 : ℝ) < p - 1 / 2 by linarith) hNr
    dsimp only [a]
    linarith only [h]
  have ha₀ := zero_lt_one.trans ha
  have hinv := (inv_lt_one₀ ha₀).mpr ha
  let B := (a - a⁻¹) / 2 * (1 - a⁻¹)⁻¹
  have hB : 0 < B := mul_pos (div_pos (by linarith only [ha, hinv]) (by norm_num))
    (inv_pos.mpr (sub_pos.mpr hinv))
  let d := 1 - (a + a⁻¹) / 2 + (p - 1 / 2) / (N : ℝ) * (a - a⁻¹)
  have hd : 0 < d := minimumOccupation_tilt_drift_pos hp₀ hN
  let e := d / ((N : ℝ) + 1)
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨e⁻¹, inv_pos.mpr he, ?_⟩
  intro m hmN T hT ε hε
  obtain ⟨c, hc, hprob⟩ := group_stopped_weighted_jump_failure_le_exp (N := N) hp₀ hp₁ m T hT hB (mul_pos he hε)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hprob] with L hL
  intro σ J hJ S hσ hσtop hS
  let f (n : ℕ) (i : Fin N) (U : Array N) :=
    minimumOccupationCoeff a J (S U)
      (fun j => (trajectory p m U n).pos j) i
  have hf (n : ℕ) (i : Fin N) : Measurable[groupFilt J p m n] (f n i) := by
    have hX : Measurable[groupFilt J p m n]
        (fun U : Array N => fun j : Fin N => (trajectory p m U n).pos j) := by
      let _ : MeasurableSpace (Array N) := groupFilt J p m n
      exact measurable_pi_lambda _ (fun j => (Swarming.Enl.enl_pos_measurable p m n le_rfl j).mono
        (le_sup_left : Swarming.Enl.enlFilt p m n ≤ groupFilt J p m n) le_rfl)
    have hS' : Measurable[groupFilt J p m n] S :=
      hS.mono (le_sup_right : readMeas (outsideReads J) ≤ groupFilt J p m n) le_rfl
    exact measurable_minimumOccupationCoeff_comp (M := groupFilt J p m n) a J i S
      (fun U j => (trajectory p m U n).pos j) hS' hX
  have hfB (n : ℕ) (i : Fin N) (U : Array N) : |f n i U| ≤ B :=
    abs_minimumOccupationCoeff_le ha J _ _ i
  have hfzero (n : ℕ) (i : Fin N) (U : Array N) (hi : i ∉ J) : f n i U = 0 := by
    simp [f, minimumOccupationCoeff, hi]
  refine (measureReal_mono ?_).trans (hL J σ f
    (fun t => (le_sup_left : Swarming.Enl.enlFilt p m t ≤ groupFilt J p m t) _ (hσ t))
    hσtop hfzero hf hfB)
  rintro U ⟨s, t, hs, hst, ht, hcond, hbad⟩
  let X (u : ℕ) (i : Fin N) := (trajectory p m U u).pos i
  let V (u : ℕ) := minimumOccupationTest a J (S U) (X u)
  have hstep (u : ℕ) (hu : u ∈ Finset.Ico s t) : V (u + 1) - V u ≤
      weightedJump p m f u U - e * (if Xmin p m U J hJ u ∈ S U then 1 else 0) := by
    obtain ⟨i, hi, hx⟩ := Finset.exists_mem_eq_inf' hJ (X u)
    change Xmin p m U J hJ u = X u i at hx
    have hm₀ : 0 ≤ X u i := hx ▸ (hcond u hu).2
    have hmi (j : Fin N) : X u i ≤ X u j :=
      (hx.symm.trans (hcond u hu).1).le.trans (RecordDefect.runMin_le (X := Xa p m U) u j)
    have hex := excited_of_isMin p m U u i hm₀ rfl hmi (show m ≤ N - 1 by omega)
    have hα (j : Fin N) : (1 : ℝ) / 2 ≤ SwarmCross.alphaFun p m u j U := by
      unfold SwarmCross.alphaFun currentAlpha rightProbability
      split <;> linarith
    have hαi : SwarmCross.alphaFun p m u i U = p := by
      unfold SwarmCross.alphaFun currentAlpha rightProbability
      exact if_pos hex
    have hjump (j : Fin N) : X (u + 1) j = X u j + 1 ∨ X (u + 1) j = X u j - 1 := by
      rcases ExcOcc.traj_step p m U j u with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [hx]
    simpa only [weightedJump, f, V, X, ExcOcc.martIncr, Swarming.Increment.inc] using
      (minimumOccupationTest_sub_le ha hp₀.le hi (S U) (fun j _ => hmi j) hjump hα hαi hd.le)
  have hsum := Finset.sum_le_sum (s := Finset.Ico s t) hstep
  rw [Finset.sum_Ico_sub V hst, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hVs : V s ≤ ((S U).card : ℝ) := (minimumOccupationTest_bounds ha₀ J (S U) (X s)).2
  have hVt : 0 ≤ V t := (minimumOccupationTest_bounds ha₀ J (S U) (X t)).1
  have hscale := mul_lt_mul_of_pos_left hbad he
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul, ← mul_assoc] at hscale
  refine ⟨s, t, hs, hst, ht, ?_⟩
  exact (by linarith only [hsum, hVs, hVt, hscale] :
    e * ε * (L : ℝ) ≤ ∑ u ∈ Finset.Ico s t, weightedJump p m f u U).trans (le_abs_self _)




-- Full probability bound, including real T and every integer L ≥ 1.
theorem outside_minimum_occupation_all_scales
    {p : ℝ} (hp₀ : (1 : ℝ) / 2 < p) (hp₁ : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m < N → ∀ T ε : ℝ, 0 < T → 0 < ε →
      ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ L : ℕ, 1 ≤ L →
        ∀ (σ : Array N → ℕ∞) (J : Finset (Fin N)) (hJ : J.Nonempty)
          (S : Array N → Finset ℤ),
        (∀ t : ℕ, MeasurableSet[Swarming.Enl.enlFilt p m t] {U | σ U = (t : ℕ∞)}) →
        arrayMeasure N {U | σ U = ⊤} = 0 →
        Measurable[readMeas (outsideReads J)] S →
        (arrayMeasure N).real {U |
          ∃ s t : ℕ, (σ U).toNat ≤ s ∧ s ≤ t ∧ t ≤ (σ U).toNat + ⌊T * (L : ℝ)⌋₊ ∧
            (∀ u ∈ Finset.Ico s t,
              Xmin p m U J hJ u = RecordDefect.runMin (Xa p m U) u ∧
              0 ≤ Xmin p m U J hJ u) ∧
            C * ((S U).card : ℝ) + ε * (L : ℝ) <
              ∑ u ∈ Finset.Ico s t, (if Xmin p m U J hJ u ∈ S U then (1 : ℝ) else 0)}
          ≤ K * Real.exp (-c * (L : ℝ)) := by
  obtain ⟨C,hC,h⟩ := outside_minimum_occupation_failure_le_exp (N := N) hp₀ hp₁
  refine ⟨C,hC,?_⟩
  intro m hmN T ε hT hε
  obtain ⟨k,hk⟩ := exists_nat_gt T
  have hk₀ : 1 ≤ k := by
    by_contra hn
    have he : k = 0 := by omega
    rw [he, Nat.cast_zero] at hk
    linarith
  obtain ⟨c,hc,hprob⟩ := h m hmN k hk₀ hε
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hprob
  let K := Real.exp (c * (L₀ : ℝ))
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (mul_nonneg hc.le (Nat.cast_nonneg _))
  refine ⟨c,K,hc,Real.exp_pos _,?_⟩
  intro L hL σ J hJ S hσ htop hS
  by_cases hlarge : L₀ ≤ L
  · have hf : ⌊T * (L : ℝ)⌋₊ ≤ k * L := by
      have hle : (↑⌊T * (L : ℝ)⌋₊ : ℝ) ≤ (↑(k * L) : ℝ) := by
        rw [Nat.cast_mul]
        exact (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))
      exact_mod_cast hle
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      ((hL₀ L hlarge σ J hJ S hσ htop hS).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hK))
    rintro U ⟨s,t,hs,hst,ht,hcond,hbad⟩
    exact ⟨s,t,hs,hst,ht.trans (Nat.add_le_add_left hf _),hcond,hbad⟩
  · refine measureReal_le_one.trans ?_
    change 1 ≤ Real.exp (c * (L₀ : ℝ)) * Real.exp (-c * (L : ℝ))
    rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hle : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (show L ≤ L₀ by omega)
    linarith only [mul_le_mul_of_nonneg_left hle hc.le]

end GroupOccupation

end GroupFiltration


section RecordMoments

open Finset SwarmRawTimeStrictSum RawInitialPathLaw

private theorem tsum_measure_before_eq_mul_limsup
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → ℕ} (hD : Measurable D) (A : ℕ → Set Ω) (hA : ∀ r, MeasurableSet (A r))
    (q : ℕ → ℝ)
    (hpos : 0 < (∫⁻ ω, (D ω : ℝ≥0∞) ∂μ).toReal)
    (hfin : (∫⁻ ω, (D ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hlim : Tendsto q atTop
      (𝓝 ((∑' r : ℕ, μ.real {ω | r < D ω ∧ ω ∈ A r}) / (∫⁻ ω, (D ω : ℝ≥0∞) ∂μ).toReal))) :
    (∑' r : ℕ, μ {ω | r < D ω ∧ ω ∈ A r}) =
      (∫⁻ ω, (D ω : ℝ≥0∞) ∂μ) * ENNReal.ofReal (limsup q atTop) := by
  let b := ∫⁻ ω, (D ω : ℝ≥0∞) ∂μ
  let B (r : ℕ) := {ω | r < D ω ∧ ω ∈ A r}
  let a := ∑' r : ℕ, μ (B r)
  have ha : a ≠ ∞ := by
    apply ne_top_of_le_ne_top hfin
    change (∑' r : ℕ, μ (B r)) ≤ b
    rw [tsum_measure_before_eq_lintegral_count μ hD A hA]
    apply lintegral_mono
    intro ω
    calc
      _ ≤ ∑ _ ∈ Finset.range (D ω), (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun r _ => indicator_le_self' (fun _ _ => zero_le) ω
      _ = _ := by simp
  have he : limsup q atTop = a.toReal / b.toReal := by
    rw [hlim.limsup_eq]
    congr 1
    exact (ENNReal.tsum_toReal_eq (fun r => measure_ne_top μ (B r))).symm
  change a = b * ENNReal.ofReal (limsup q atTop)
  calc
    a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ = ENNReal.ofReal (b.toReal * limsup q atTop) := by
      rw [he, mul_comm b.toReal, div_mul_cancel₀ _ hpos.ne']
    _ = _ := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]



-- Summability of the weighted stretched exponential bound.
private theorem summable_weighted_duration_bound {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (2 * (n : ℝ) + 1) * Real.exp (-c * (n : ℝ) ^ (1 / 3 : ℝ))) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (-9)).comp_tendsto
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hp : (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-9 : ℝ)) =
      fun n : ℕ => (n : ℝ) ^ (-3 : ℝ) := by
    funext n
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hb := h.bound (show (0 : ℝ) < 1 by norm_num)
  apply (Real.summable_nat_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)).mul_left 3 |>.of_norm_bounded_eventually_nat
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnge : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  change ‖Real.exp (-c * (n : ℝ) ^ (1 / 3 : ℝ))‖ ≤
    1 * ‖((n : ℝ) ^ (1 / 3 : ℝ)) ^ (-9 : ℝ)‖ at hn
  rw [congrFun hp n] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg hnpos.le _), one_mul] at hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (3 * (n : ℝ)) * (n : ℝ) ^ (-3 : ℝ) :=
      mul_le_mul (by linarith) hn (Real.exp_pos _).le (by positivity)
    _ = 3 * (n : ℝ) ^ (-2 : ℝ) := by
      rw [mul_assoc]
      congr 1
      calc
        (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num

-- The square of a natural number as a sum of successive odd integers.
private theorem sum_odd_ennreal (k : ℕ) :
    (∑ u ∈ range k, ((2*u+1 : ℕ) : ℝ≥0∞)) = ((k^2 : ℕ) : ℝ≥0∞) := by
  have he : (∑ u ∈ range k, (2*u+1 : ℕ)) = k^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  exact_mod_cast he

-- Lemma record-average: finite second moment of record durations before D.
theorem record_duration_second_moment (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
    (∫⁻ U, ∑ r ∈ range (firstLevel p m U),
      (((recordDuration (posPath p m U) r).toNat ^ 2 : ℕ) : ℝ≥0∞) ∂μ) ≠ ∞ := by
  dsimp only
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let _ : IsProbabilityMeasure μ := SwarmFB.seedCond_isProbabilityMeasure
    (SwarmSeed.strictPos_measure_ne_zero hp₀ hp₁ hm hN)
  let D := firstLevel (N := N) p m
  let X := posPath (N := N) p m
  let b := ∫⁻ U, (D U : ℝ≥0∞) ∂μ
  let A (r u : ℕ) := {U : Array N | (u : ℕ∞) < recordDuration (X U) r}
  let q (u : ℕ) := limsup (fun r => (arrayMeasure N).real (A r u)) atTop
  have hD := measurable_firstLevel (N := N) p m
  have hA (r u : ℕ) : MeasurableSet (A r u) :=
    ((measurable_recordDuration r).comp (measurable_posPath p m N))
      (MeasurableSet.of_discrete (s := Set.Ioi (u : ℕ∞)))
  have hb₀ : 0 < b.toReal :=
    (tendsto_record_duration_tail_occupation hp₀ hp₁ hm hN 0).1
  have hb : b ≠ ∞ :=
    (tendsto_record_duration_tail_occupation hp₀ hp₁ hm hN 0).2.1
  have hfactor (u : ℕ) : (∑' r : ℕ, μ {U | r < D U ∧ U ∈ A r u}) =
      b * ENNReal.ofReal (q u) :=
    tsum_measure_before_eq_mul_limsup μ hD (fun r => A r u) (fun r => hA r u)
      _ hb₀ hb (tendsto_record_duration_tail_occupation hp₀ hp₁ hm hN u).2.2
  have hq (u : ℕ) : 0 ≤ q u := by
    change 0 ≤ limsup _ atTop
    rw [(tendsto_record_duration_tail_occupation (N := N) hp₀ hp₁ hm hN u).2.2.limsup_eq]
    exact div_nonneg (tsum_nonneg fun _ => measureReal_nonneg) ENNReal.toReal_nonneg
  obtain ⟨C,c,hC,hc,_,hW⟩ := record_interval_tails N m p hN hm hp₀ hp₁
  have htail : ∀ᶠ u : ℕ in atTop, q u ≤ C * Real.exp (-c * (u : ℝ) ^ (1 / 3 : ℝ)) := by
    filter_upwards [hW, eventually_ge_atTop (1 : ℕ)] with u hu hu₁
    by_cases h : m < N
    · rw [if_pos h] at hu
      refine hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu₁) (by norm_num)
    · rwa [if_neg h] at hu
  have hs : Summable (fun u : ℕ => (2 * (u : ℝ) + 1) * q u) := by
    apply ((summable_weighted_duration_bound hc).mul_left C).of_norm_bounded_eventually_nat
    filter_upwards [htail] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hq u))]
    calc
      _ ≤ (2 * (u : ℝ) + 1) * (C * Real.exp (-c * (u : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
  let B (r u : ℕ) := {U : Array N | r < D U ∧ U ∈ A r u}
  let g (r u : ℕ) := (B r u).indicator (fun _ => (((2*u+1 : ℕ) : ℝ≥0∞)))
  have hB (r u : ℕ) : MeasurableSet (B r u) :=
    (measurableSet_Ioi.preimage hD).inter (hA r u)
  have hg (r u : ℕ) : Measurable (g r u) := measurable_const.indicator (hB r u)
  have hbound : (∫⁻ U, ∑ r ∈ range (D U),
      (((recordDuration (X U) r).toNat ^ 2 : ℕ) : ℝ≥0∞) ∂μ) ≤
      ∫⁻ U, ∑' u : ℕ, ∑' r : ℕ, g r u U ∂μ := by
    apply lintegral_mono
    intro U
    change (∑ r ∈ range (D U), (((recordDuration (X U) r).toNat ^ 2 : ℕ) : ℝ≥0∞))
      ≤ ∑' u : ℕ, ∑' r : ℕ, g r u U
    rw [ENNReal.tsum_comm]
    calc
      _ ≤ ∑ r ∈ range (D U), ∑' u : ℕ, g r u U := by
        apply sum_le_sum
        intro r hr
        rw [← sum_odd_ennreal]
        calc
          _ = ∑ u ∈ range (recordDuration (X U) r).toNat, g r u U := by
            apply sum_congr rfl
            intro u hu
            have hlt : (u : ℕ∞) < recordDuration (X U) r := by
              have h := mem_range.mp hu
              exact (ENat.natCast_lt_natCast.mpr h).trans_le (ENat.natCast_toNat_le_self _)
            change ((2*u+1 : ℕ) : ℝ≥0∞) = (B r u).indicator
              (fun _ => (((2*u+1 : ℕ) : ℝ≥0∞))) U
            rw [Set.indicator_of_mem (show U ∈ B r u from ⟨mem_range.mp hr,hlt⟩)]
          _ ≤ _ := ENNReal.sum_le_tsum _
      _ ≤ _ := ENNReal.sum_le_tsum _
  -- Expand both sums by Tonelli's theorem.
  have htotal : (∫⁻ U, ∑' u : ℕ, ∑' r : ℕ, g r u U ∂μ) =
      b * ∑' u : ℕ, ENNReal.ofReal ((2 * (u : ℝ) + 1) * q u) := by
    rw [lintegral_tsum (fun u => (Measurable.tsum fun r => hg r u).aemeasurable),
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro u
    rw [lintegral_tsum (fun r => (hg r u).aemeasurable)]
    have hinner : (∑' r : ℕ, ∫⁻ U, g r u U ∂μ) =
        (((2*u+1 : ℕ) : ℝ≥0∞)) * ∑' r : ℕ, μ (B r u) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      dsimp only [g]
      rw [lintegral_indicator (hB r u), setLIntegral_const]
    have hcast : ENNReal.ofReal (2 * (u : ℝ) + 1) = ((2*u+1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast (2*u+1)]
      push_cast
      rfl
    rw [hinner, hfactor u, ENNReal.ofReal_mul (by positivity), hcast]
    ac_rfl
  exact ne_top_of_le_ne_top (by rw [htotal]; exact ENNReal.mul_ne_top hb hs.tsum_ofReal_ne_top) hbound

end RecordMoments


section FirstRegenerationIndependence

open RawInitialPathLaw SwarmSeg Swarming.Trajectory SwarmRawTimeStrictSum

-- At a fixed first-regeneration level and time, allow every measurable
-- condition on the finite path before the regeneration.
theorem first_regeneration_past_factor (N m : ℕ) (p : ℝ)
    (q : LevelTime)
    (hV : arrayMeasure N {U : Array N | posPath p m U ∈ strictPos (N := N)} ≠ 0)
    (A : Set (Fin (q.1.2 + 1) → Fin N → ℤ)) (hA : MeasurableSet A)
    (B : Set (RegenPath.Path N)) (hB : MeasurableSet B) :
    arrayMeasure N (rawFirstCell p m q B ∩ {U | pastProj p m q.1.2 U ∈ A}) =
      arrayMeasure N (rawFirstCell p m q Set.univ ∩ {U | pastProj p m q.1.2 U ∈ A}) *
        normalizedStrictLaw p m N B := by
  let V := arrayMeasure N {U : Array N | posPath p m U ∈ strictPos (N := N)}
  let C := rawPrefix (N := N) q.1.2 (q.1.1 : ℤ) ∩ A
  let M := arrayMeasure N (recordPastSet p m q.1.2 (q.1.1 : ℤ) C)
  have hC : MeasurableSet C := (measurableSet_rawPrefix q.1.2 (q.1.1 : ℤ)).inter hA
  have he (E : Set (RegenPath.Path N)) (hE : MeasurableSet E) :
      arrayMeasure N (rawFirstCell p m q E ∩ {U | pastProj p m q.1.2 U ∈ A}) =
        M * arrayMeasure N {U : Array N | posPath p m U ∈ strictPos (N := N) ∩ E} := by
    have hf := freshlawStrict_past p m q.1.2 (q.1.1 : ℤ) hC hE
    have hEq : rawFirstCell p m q E ∩ {U | pastProj p m q.1.2 U ∈ A} =
        {U | RecordAt p m U q.1.2 (q.1.1 : ℤ) ∧
          pastProj p m q.1.2 U ∈ C ∧
          relFuture p m U q.1.2 (q.1.1 : ℤ) ∈ strictPos (N := N) ∩ E} := by
      ext U
      simp only [rawFirstCell, Set.mem_inter_iff, Set.mem_setOf_eq, C]
      tauto
    rw [hEq]
    exact hf
  have htotal : arrayMeasure N (rawFirstCell p m q Set.univ ∩
      {U | pastProj p m q.1.2 U ∈ A}) = M * V := by
    simpa only [Set.inter_univ, V] using he Set.univ MeasurableSet.univ
  rw [he B hB, htotal, normalizedStrictLaw_apply p m N hB]
  change _ = (M * V) * (V⁻¹ * _)
  rw [mul_assoc M V, ← mul_assoc V, ENNReal.mul_inv_cancel hV (measure_ne_top _ _), one_mul]

-- Every measurable event of the stopped finite path, specified separately
-- for each possible first-regeneration level and time.
theorem first_regeneration_independence (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (A : (q : LevelTime) → Set (Fin (q.1.2 + 1) → Fin N → ℤ))
    (hA : ∀ q, MeasurableSet (A q))
    (B : Set (RegenPath.Path N)) (hB : MeasurableSet B) :
    let H := ⋃ q : LevelTime, rawFirstCell p m q Set.univ ∩
      {U | pastProj p m q.1.2 U ∈ A q}
    arrayMeasure N (H ∩ {U | firstFutureZ p m U ∈ B}) =
      arrayMeasure N H * (SwarmFB.seedCond (p := p) (m := m) (N := N)).map (posPath p m) B := by
  dsimp only
  let H (q : LevelTime) := rawFirstCell p m q Set.univ ∩
      {U : Array N | pastProj p m q.1.2 U ∈ A q}
  let K (q : LevelTime) := rawFirstCell p m q B ∩
      {U : Array N | pastProj p m q.1.2 U ∈ A q}
  have hN₀ : 0 < N := by omega
  have hV : arrayMeasure N {U : Array N | posPath p m U ∈ strictPos (N := N)} ≠ 0 :=
    SwarmSeed.strictPos_measure_ne_zero hp₀ hp₁ hm hN
  have hHd : Pairwise (fun q r => Disjoint (H q) (H r)) := by
    intro q r hqr
    exact (pairwise_disjoint_rawFirstCell p m Set.univ hN₀ hqr).mono
      Set.inter_subset_left Set.inter_subset_left
  have hKd : Pairwise (fun q r => Disjoint (K q) (K r)) := by
    intro q r hqr
    exact (pairwise_disjoint_rawFirstCell p m B hN₀ hqr).mono
      Set.inter_subset_left Set.inter_subset_left
  have hHm (q : LevelTime) : MeasurableSet (H q) :=
    (measurableSet_rawFirstCell p m q MeasurableSet.univ).inter
      ((measurable_pastProj p m q.1.2 N) (hA q))
  have hKm (q : LevelTime) : MeasurableSet (K q) :=
    (measurableSet_rawFirstCell p m q hB).inter
      ((measurable_pastProj p m q.1.2 N) (hA q))
  have heq : (⋃ q, H q) ∩ {U | firstFutureZ p m U ∈ B} = ⋃ q, K q := by
    ext U
    constructor
    · rintro ⟨hU,hB'⟩
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hU
      have hf := firstFutureZ_eq_of_rawFirstCell p m q hN₀ hq.1
      change firstFutureZ p m U ∈ B at hB'
      rw [hf] at hB'
      have hcell := (mem_rawFirstCell p m q Set.univ U).mp hq.1
      exact Set.mem_iUnion.mpr ⟨q,(mem_rawFirstCell p m q B U).mpr
        ⟨hcell.1,hcell.2.1,hB'⟩,hq.2⟩
    · intro hU
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hU
      have hcell := (mem_rawFirstCell p m q B U).mp hq.1
      have hwhole : U ∈ rawFirstCell p m q Set.univ :=
        (mem_rawFirstCell p m q Set.univ U).mpr ⟨hcell.1,hcell.2.1,Set.mem_univ _⟩
      refine ⟨Set.mem_iUnion.mpr ⟨q,hwhole,hq.2⟩,?_⟩
      change firstFutureZ p m U ∈ B
      rw [firstFutureZ_eq_of_rawFirstCell p m q hN₀ hwhole]
      exact hcell.2.2
  change arrayMeasure N ((⋃ q, H q) ∩ {U | firstFutureZ p m U ∈ B}) = _
  rw [heq, measure_iUnion hKd hKm, measure_iUnion hHd hHm,
    ← normalizedStrictLaw_eq_seedCond_map, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun q => first_regeneration_past_factor N m p q hV (A q) (hA q) B hB


-- Before the first regeneration, membership of the strict positivity event
-- is determined by the finite path, since the remaining path stays above d.
def positivePrefix (N t : ℕ) : Set (Fin (t+1) → Fin N → ℤ) :=
  {Y | ∀ k : Fin (t+1), 0 < k.val → ∀ i, 0 < Y k i}

private theorem measurableSet_positivePrefix (N t : ℕ) :
    MeasurableSet (positivePrefix N t) := by
  classical
  have he : positivePrefix N t =
      ⋂ k : Fin (t+1), ⋂ (_ : 0 < k.val), ⋂ i : Fin N,
        {Y : Fin (t+1) → Fin N → ℤ | 0 < Y k i} := by
    ext Y
    simp [positivePrefix]
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun i =>
      (by fun_prop : Measurable fun Y : Fin (t+1) → Fin N → ℤ => Y k i) measurableSet_Ioi

private theorem seed_mem_iff_positivePrefix (N m : ℕ) (p : ℝ)
    (q : LevelTime) (B : Set (RegenPath.Path N)) (U : Array N)
    (hU : U ∈ rawFirstCell p m q B) :
    U ∈ SwarmFB.seedSet (p := p) (m := m) (N := N) ↔
      pastProj p m q.1.2 U ∈ positivePrefix N q.1.2 := by
  have hc := hU
  change RecordAt p m U q.1.2 (q.1.1 : ℤ) ∧
    pastProj p m q.1.2 U ∈ rawPrefix q.1.2 (q.1.1 : ℤ) ∧
      relFuture p m U q.1.2 (q.1.1 : ℤ) ∈ strictPos ∩ B at hc
  change posPath p m U ∈ strictPos ↔ _
  rw [mem_strictPos]
  constructor
  · intro h k hk i
    exact h.2 k.val hk i
  · intro h
    refine ⟨posPath_zero p m U, ?_⟩
    intro n hn i
    by_cases ht : n ≤ q.1.2
    · exact h ⟨n, Nat.lt_succ_of_le ht⟩ hn i
    · have hnt : 0 < n - q.1.2 := by omega
      have hfuture := (mem_strictPos.mp hc.2.2.1).2 (n-q.1.2) hnt i
      change 0 < (trajectory p m U (q.1.2+(n-q.1.2))).pos i - (q.1.1 : ℤ) at hfuture
      rw [Nat.add_sub_of_le (by omega : q.1.2 ≤ n)] at hfuture
      change 0 < (trajectory p m U n).pos i
      have hd : (0 : ℤ) < (q.1.1 : ℤ) := by exact_mod_cast (show 0 < q.1.1 by have := q.2; omega)
      omega

theorem seed_regeneration_past_factor (N m : ℕ) (p : ℝ)
    (q : LevelTime)
    (hV : arrayMeasure N (SwarmFB.seedSet (p := p) (m := m) (N := N)) ≠ 0)
    (A : Set (Fin (q.1.2+1) → Fin N → ℤ)) (hA : MeasurableSet A)
    (B : Set (RegenPath.Path N)) (hB : MeasurableSet B) :
    let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
    μ (rawFirstCell p m q B ∩ {U | pastProj p m q.1.2 U ∈ A}) =
      μ (rawFirstCell p m q univ ∩ {U | pastProj p m q.1.2 U ∈ A}) *
        normalizedStrictLaw p m N B := by
  dsimp only
  let V := SwarmFB.seedSet (p := p) (m := m) (N := N)
  let A' := A ∩ positivePrefix N q.1.2
  have hA' : MeasurableSet A' := hA.inter (measurableSet_positivePrefix N _)
  have he (E : Set (RegenPath.Path N)) :
      V ∩ (rawFirstCell p m q E ∩ {U | pastProj p m q.1.2 U ∈ A}) =
        rawFirstCell p m q E ∩ {U | pastProj p m q.1.2 U ∈ A'} := by
    ext U
    constructor
    · rintro ⟨hV', hE, hA''⟩
      exact ⟨hE,hA'',(seed_mem_iff_positivePrefix N m p q E U hE).mp hV'⟩
    · rintro ⟨hE,hA'',hpos⟩
      exact ⟨(seed_mem_iff_positivePrefix N m p q E U hE).mpr hpos,hE,hA''⟩
  rw [SwarmFB.seedCond_apply SwarmFB.measurableSet_seedSet,
    SwarmFB.seedCond_apply SwarmFB.measurableSet_seedSet, he B, he univ]
  rw [first_regeneration_past_factor N m p q hV A' hA' B hB, mul_assoc]


theorem seed_regeneration_independence (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (A : (q : LevelTime) → Set (Fin (q.1.2 + 1) → Fin N → ℤ))
    (hA : ∀ q, MeasurableSet (A q))
    (B : Set (RegenPath.Path N)) (hB : MeasurableSet B) :
    let H := ⋃ q : LevelTime, rawFirstCell p m q Set.univ ∩
      {U | pastProj p m q.1.2 U ∈ A q}
    let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
    μ (H ∩ {U | firstFutureZ p m U ∈ B}) =
      μ H * (SwarmFB.seedCond (p := p) (m := m) (N := N)).map (posPath p m) B := by
  dsimp only
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let H (q : LevelTime) := rawFirstCell p m q Set.univ ∩
      {U : Array N | pastProj p m q.1.2 U ∈ A q}
  let K (q : LevelTime) := rawFirstCell p m q B ∩
      {U : Array N | pastProj p m q.1.2 U ∈ A q}
  have hN₀ : 0 < N := by omega
  have hV : arrayMeasure N {U : Array N | posPath p m U ∈ strictPos (N := N)} ≠ 0 :=
    SwarmSeed.strictPos_measure_ne_zero hp₀ hp₁ hm hN
  have hHd : Pairwise (fun q r => Disjoint (H q) (H r)) := by
    intro q r hqr
    exact (pairwise_disjoint_rawFirstCell p m Set.univ hN₀ hqr).mono
      Set.inter_subset_left Set.inter_subset_left
  have hKd : Pairwise (fun q r => Disjoint (K q) (K r)) := by
    intro q r hqr
    exact (pairwise_disjoint_rawFirstCell p m B hN₀ hqr).mono
      Set.inter_subset_left Set.inter_subset_left
  have hHm (q : LevelTime) : MeasurableSet (H q) :=
    (measurableSet_rawFirstCell p m q MeasurableSet.univ).inter
      ((measurable_pastProj p m q.1.2 N) (hA q))
  have hKm (q : LevelTime) : MeasurableSet (K q) :=
    (measurableSet_rawFirstCell p m q hB).inter
      ((measurable_pastProj p m q.1.2 N) (hA q))
  have heq : (⋃ q, H q) ∩ {U | firstFutureZ p m U ∈ B} = ⋃ q, K q := by
    ext U
    constructor
    · rintro ⟨hU,hB'⟩
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hU
      have hf := firstFutureZ_eq_of_rawFirstCell p m q hN₀ hq.1
      change firstFutureZ p m U ∈ B at hB'
      rw [hf] at hB'
      have hcell := (mem_rawFirstCell p m q Set.univ U).mp hq.1
      exact Set.mem_iUnion.mpr ⟨q,(mem_rawFirstCell p m q B U).mpr
        ⟨hcell.1,hcell.2.1,hB'⟩,hq.2⟩
    · intro hU
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hU
      have hcell := (mem_rawFirstCell p m q B U).mp hq.1
      have hwhole : U ∈ rawFirstCell p m q Set.univ :=
        (mem_rawFirstCell p m q Set.univ U).mpr ⟨hcell.1,hcell.2.1,Set.mem_univ _⟩
      refine ⟨Set.mem_iUnion.mpr ⟨q,hwhole,hq.2⟩,?_⟩
      change firstFutureZ p m U ∈ B
      rw [firstFutureZ_eq_of_rawFirstCell p m q hN₀ hwhole]
      exact hcell.2.2
  change μ ((⋃ q, H q) ∩ {U | firstFutureZ p m U ∈ B}) = _
  rw [heq, measure_iUnion hKd hKm, measure_iUnion hHd hHm,
    ← normalizedStrictLaw_eq_seedCond_map, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun q => seed_regeneration_past_factor N m p q hV (A q) (hA q) B hB

end FirstRegenerationIndependence


section SeparatedGroups

open Swarming.Trajectory SepGroup.Model Cookie SwarmJointDrift

-- Proposition group: all deterministic comparisons, for the actual trajectory.
theorem separated_group_gap (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (U : Array N) (n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hsep : Sep p m U n I J) :
    0 ≤ ((I.inf' hI (fun i => X p m U n i) : ℤ) : ℝ) -
          ((J.sup' hJ (fun j => X p m U n j) : ℤ) : ℝ) ∧
      ((I.inf' hI (fun i => X p m U n i) : ℤ) : ℝ) -
          ((J.sup' hJ (fun j => X p m U n j) : ℤ) : ℝ) ≤ WA p m U n I J hI hJ := by
  refine ⟨?_, gap_le_WA p m U hp₀.le hp₁.le hI hJ hsep⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hI (fun i => X p m U n i)
  obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_sup' hJ (fun j => X p m U n j)
  rw [he,hf]
  have h := hsep.2 i hi j hj
  have hmax : X p m U n j ≤ runMax p m U j n := by
    exact Finset.le_sup' (fun t => (trajectory p m U t).pos j) (Finset.mem_range.mpr (by omega))
  exact sub_nonneg.mpr (by exact_mod_cast (show X p m U n j ≤ X p m U n i by omega))

theorem group_potential_comparison (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (U : Array N) (n : ℕ)
    (A : Finset (Fin N)) (i : Fin N) (hi : i ∈ A) :
    (∀ x : ℕ, (x : ℤ) < runMax p m U i n →
      omegaAt p m U i (x : ℤ) ≤ wA p m U n A x ∧
      hfix (wA p m U n A) x ≤ hfix (omegaN p m U i) x) ∧
    hfix (wA p m U n A) (runMax p m U i n).toNat ≤
      hprev (omegaN p m U i) (runMax p m U i n).toNat + 2 := by
  have hi' : i ∈ (Aᶜ)ᶜ := by simpa
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ⟨by simpa using omegaAt_le_wA p m U hp₀.le (n := n) (J := Aᶜ) hi' hx,
      by simpa using hcomp_h p m U hp₀.le hp₁.le (n := n) (J := Aᶜ) hi' hx⟩
  · simpa using hcomp_h_runMax p m U hp₀.le hp₁.le (n := n) (J := Aᶜ) hi'

-- The position-filtration version; the revealed-uniform version is separate.
theorem separated_group_position_drift (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) (hJ : J.Nonempty) (hid : Disjoint I J) :
    condExp (posFilt N p m n) (arrayMeasure N)
      (fun U => ({U | Sep p m U n I J}).indicator
        (fun U => WA p m U (n + 1) I J hI hJ - WA p m U n I J hI hJ) U)
      ≤ᵐ[arrayMeasure N] 0 :=
  SwarmJointDrift.Wdrift_sep hp₀ hp₁ m n I J hI hJ hid

end SeparatedGroups


section EnlargedGroupDrift
open ProbabilityTheory Swarming Swarming.Trajectory Swarming.Model SepGroup.Model Cookie SwarmJointDrift SwarmM3 SwarmCross
open Swarming.Enl (hZpot stepDownInd hZpot_of_nonpos hZpot_of_nonneg)
variable {N : ℕ}

set_option maxHeartbeats 4000000

private theorem enl_HA_drift_of_subset {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m : ℕ) (n : ℕ)
    (A : Finset (Fin N)) (i : Fin N) {A₀ : Set (Array N)}
    (hA₀ : MeasurableSet[posFilt N p m n] A₀)
    (hsub : A₀ ⊆ {U | 0 ≤ X p m U n i}) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator
        (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U)
    =ᵐ[arrayMeasure N]
      fun U => A₀.indicator
        (fun U => 1 + (SwarmCross.alphaFun p m n i U - wA p m U n A (X p m U n i).toNat) *
          (Cookie.hfix (wA p m U n A) (X p m U n i).toNat
            + Cookie.hprev (wA p m U n A) (X p m U n i).toNat)) U := by
  classical
  haveI hprob : IsProbabilityMeasure (arrayMeasure N) := arrayMeasure_isProbabilityMeasure N
  have hp : 1 / 2 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  -- adaptedness and bounds of the two restricted potential steps
  have hupM := measurable_indicator_hZpot_posFilt (N := N) p m n A i hA₀
  have hdnM := measurable_indicator_hZpot_pred_posFilt (N := N) p m n A i hA₀
  have hble : ∀ U : Array N, ‖A₀.indicator
      (fun U => hZpot (hA p m U n A) (X p m U n i)) U‖
        ≤ 2 * ((n + 1 : ℕ) : ℝ) + 5 := by
    intro U
    by_cases hU : U ∈ A₀
    · rw [Set.indicator_of_mem hU, Real.norm_eq_abs]
      have h1 := abs_hZpot_le (p := p) (m := m) (n := n) (U := U) (A := A) (M := n) hp hp1'
        (abs_X_le p m U n i)
      have h2 : (2 * (n : ℝ) + 5) ≤ 2 * ((n + 1 : ℕ) : ℝ) + 5 := by
        push_cast
        linarith
      linarith
    · rw [Set.indicator_of_notMem hU]
      simp only [norm_zero]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  have hblp : ∀ U : Array N, ‖A₀.indicator
      (fun U => hZpot (hA p m U n A) (X p m U n i - 1)) U‖
        ≤ 2 * ((n + 1 : ℕ) : ℝ) + 5 := by
    intro U
    by_cases hU : U ∈ A₀
    · rw [Set.indicator_of_mem hU, Real.norm_eq_abs]
      refine abs_hZpot_le (p := p) (m := m) (n := n) (U := U) (A := A) (M := n + 1) hp hp1' ?_
      have h := abs_X_le p m U n i
      rw [abs_le] at h ⊢
      push_cast
      omega
    · rw [Set.indicator_of_notMem hU]
      simp only [norm_zero]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  -- the enlarged-filtration drift of `Swarming.Enl`
  have hpf : posFilt N p m n ≤ Swarming.Enl.enlFilt p m n :=
    (Swarming.Enl.posFilt_le_enlFilt (N := N) p m) n
  have hA₀E : MeasurableSet[Swarming.Enl.enlFilt p m n] A₀ := hpf A₀ hA₀
  have hupE : Measurable[Swarming.Enl.enlFilt p m n]
      (fun U : Array N => A₀.indicator (fun U => hZpot (hA p m U n A) (X p m U n i)) U) :=
    Measurable.mono hupM hpf le_rfl
  have hdnE : Measurable[Swarming.Enl.enlFilt p m n]
      (fun U : Array N => A₀.indicator (fun U => hZpot (hA p m U n A) (X p m U n i - 1)) U) :=
    Measurable.mono hdnM hpf le_rfl
  have hE := Swarming.Enl.condExp_drift_of_adapted (N := N) hp0 hp1
    (m := m) (n := n) (fun U => hA p m U n A) i (A := A₀) hA₀E hupE hdnE
    (2 * ((n + 1 : ℕ) : ℝ) + 5) (by positivity)
    (fun U => hble U) (fun U => hblp U)
  -- translate `Hpot` into the group potential `HA`
  have htrans : (fun U : Array N => A₀.indicator
        (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U)
      =ᵐ[arrayMeasure N] (fun U : Array N => A₀.indicator
        (fun U => SwarmOcc.Hpot (hA p m U n A) (X p m U (n + 1) i)
          - SwarmOcc.Hpot (hA p m U n A) (X p m U n i)) U) := by
    refine Filter.EventuallyEq.of_eq ?_
    funext U
    simp only [HA_eq_Hpot]
  have hE' : condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U : Array N => A₀.indicator
        (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U)
      =ᵐ[arrayMeasure N] fun U => A₀.indicator
        (fun U => SwarmCross.alphaFun p m n i U * hZpot (hA p m U n A) (X p m U n i)
          - (1 - SwarmCross.alphaFun p m n i U) * hZpot (hA p m U n A) (X p m U n i - 1)) U :=
    (condExp_congr_ae htrans).trans hE
  refine hE'.trans (Filter.EventuallyEq.of_eq ?_)
  funext U
  by_cases hU : U ∈ A₀
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
    exact hZpot_rhs_eq hp hp1' m n U A i (hsub hU)
  · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]


private theorem enl_HA_drift_corr {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m n : ℕ)
    (A : Finset (Fin N)) (i : Fin N) {A₀ : Set (Array N)}
    (hA₀ : MeasurableSet[posFilt N p m n] A₀) (hsub : A₀ ⊆ {U | 0 ≤ X p m U n i}) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator
        (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U)
    =ᵐ[arrayMeasure N]
      fun U => A₀.indicator (fun U => 1 + corr p m U n A i) U := by
  refine (enl_HA_drift_of_subset hp0 hp1 m n A i hA₀ hsub).trans ?_
  refine Filter.EventuallyEq.of_eq ?_
  funext U
  by_cases hU : U ∈ A₀
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
    simp only [corr, alphaFun_eq_rightProb]
  · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]

private theorem enl_condExp_sup'_le (p : ℝ) (m : ℕ) (n : ℕ) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → Array N → ℝ} (hint : ∀ i ∈ s, Integrable (f i) (arrayMeasure N))
    (hintsup : Integrable (fun U : Array N => s.sup' hs (fun i => f i U)) (arrayMeasure N)) :
    (fun U : Array N => s.sup' hs (fun i => condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U))
      ≤ᵐ[arrayMeasure N]
      condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U : Array N => s.sup' hs (fun i => f i U)) := by
  have hmono : ∀ i ∈ s, condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i)
      ≤ᵐ[arrayMeasure N] condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U : Array N => s.sup' hs (fun i => f i U)) := by
    intro i hi
    refine condExp_mono (hint i hi) hintsup (Filter.Eventually.of_forall fun U => ?_)
    exact Finset.le_sup' (fun i => f i U) hi
  have hall : ∀ᵐ U ∂(arrayMeasure N), ∀ i ∈ s,
      condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U
        ≤ condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U : Array N => s.sup' hs (fun i => f i U)) U :=
    (Finset.eventually_all (I := s) (p := fun i U => condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U
        ≤ condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U : Array N => s.sup' hs (fun i => f i U)) U)).mpr (fun i hi => hmono i hi)
  filter_upwards [hall] with U hU
  exact Finset.sup'_le hs _ (fun i hi => hU i hi)

private theorem enl_condExp_average (p : ℝ) (m : ℕ) (n : ℕ) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → Array N → ℝ} (hint : ∀ i ∈ s, Integrable (f i) (arrayMeasure N)) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U : Array N => Swarming.Group.average s (fun i => f i U))
      =ᵐ[arrayMeasure N]
      fun U : Array N => Swarming.Group.average s
        (fun i => condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U) := by
  haveI : IsProbabilityMeasure (arrayMeasure N) := arrayMeasure_isProbabilityMeasure N
  have hcard : ((s.card : ℕ) : ℝ) ≠ 0 := by
    have := Finset.card_pos.mpr hs
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have hsum_eq : (∑ i ∈ s, f i) = (fun U : Array N => ∑ i ∈ s, f i U) := by
    funext U
    rw [Finset.sum_apply]
  have hsum : condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U : Array N => ∑ i ∈ s, f i U)
      =ᵐ[arrayMeasure N] fun U : Array N =>
        ∑ i ∈ s, condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U := by
    have hsum_eq2 : (∑ i ∈ s, condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i))
        = (fun U : Array N =>
            ∑ i ∈ s, condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U) := by
      funext U
      rw [Finset.sum_apply]
    have h := condExp_finset_sum hint (Swarming.Enl.enlFilt p m n)
    rw [hsum_eq, hsum_eq2] at h
    exact h
  have hfun : (fun U : Array N => Swarming.Group.average s (fun i => f i U))
      = fun U : Array N => ((s.card : ℕ) : ℝ)⁻¹ * ∑ i ∈ s, f i U := by
    funext U
    rw [Swarming.Group.average, div_eq_inv_mul]
  have hfun2 : (fun U : Array N => Swarming.Group.average s
        (fun i => condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U))
      = fun U : Array N => ((s.card : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ s, condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (f i) U := by
    funext U
    rw [Swarming.Group.average, div_eq_inv_mul]
  rw [hfun, hfun2]
  have hc : (((s.card : ℕ) : ℝ))⁻¹ ≠ 0 := inv_ne_zero hcard
  have hsmul : condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U : Array N => (((s.card : ℕ) : ℝ))⁻¹ * ∑ i ∈ s, f i U)
      =ᵐ[arrayMeasure N] fun U : Array N =>
        (((s.card : ℕ) : ℝ))⁻¹ *
          condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (fun U : Array N => ∑ i ∈ s, f i U) U := by
    have h := condExp_smul (𝕜 := ℝ) (μ := arrayMeasure N) (((s.card : ℕ) : ℝ))⁻¹
      (fun U : Array N => ∑ i ∈ s, f i U) (Swarming.Enl.enlFilt p m n)
    have h1 : (((s.card : ℕ) : ℝ))⁻¹ • (fun U : Array N => ∑ i ∈ s, f i U)
        = fun U : Array N => (((s.card : ℕ) : ℝ))⁻¹ * ∑ i ∈ s, f i U := by
      funext U; rw [Pi.smul_apply, smul_eq_mul]
    have h2 : (((s.card : ℕ) : ℝ))⁻¹ •
          condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (fun U : Array N => ∑ i ∈ s, f i U)
        = fun U : Array N => (((s.card : ℕ) : ℝ))⁻¹ *
            condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N) (fun U : Array N => ∑ i ∈ s, f i U) U := by
      funext U; rw [Pi.smul_apply, smul_eq_mul]
    rw [h1, h2] at h
    exact h
  refine hsmul.trans ?_
  filter_upwards [hsum] with U hU
  simp only [Pi.mul_apply, hU]

private theorem enl_indicator_HA_next {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m n : ℕ)
    (A : Finset (Fin N)) (i : Fin N) {A₀ : Set (Array N)}
    (hA₀ : MeasurableSet[posFilt N p m n] A₀) (hsub : A₀ ⊆ {U | 0 ≤ X p m U n i}) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (fun U => HA p m U n A (X p m U (n + 1) i)) U)
    =ᵐ[arrayMeasure N]
      fun U => A₀.indicator
        (fun U => 1 + corr p m U n A i + HA p m U n A (X p m U n i)) U := by
  classical
  have hprob := arrayMeasure_isProbabilityMeasure N
  haveI := hprob
  have hp : 1 / 2 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hnext : Integrable (fun U : Array N => HA p m U n A (X p m U (n + 1) i))
      (arrayMeasure N) := integrable_HA_X hp hp1' m n (n + 1) A i
  have hnow : Integrable (fun U : Array N => HA p m U n A (X p m U n i))
      (arrayMeasure N) := integrable_HA_X hp hp1' m n n A i
  have hS : Integrable (fun U : Array N => A₀.indicator
      (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U)
      (arrayMeasure N) := (hnext.sub hnow).indicator (((posFilt N p m).le n) A₀ hA₀)
  have hN : Integrable (fun U : Array N => A₀.indicator
      (fun U => HA p m U n A (X p m U n i)) U) (arrayMeasure N) := hnow.indicator (((posFilt N p m).le n) A₀ hA₀)
  have hsplit : (fun U => A₀.indicator (fun U => HA p m U n A (X p m U (n + 1) i)) U)
      = fun U => A₀.indicator
          (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U
        + A₀.indicator (fun U => HA p m U n A (X p m U n i)) U := by
    funext U
    by_cases hU : U ∈ A₀
    · simp only [Set.indicator_of_mem hU, Pi.add_apply]
      ring
    · simp only [Set.indicator_of_notMem hU, Pi.add_apply, add_zero]
  have hstrong : StronglyMeasurable[Swarming.Enl.enlFilt p m n]
      (fun U : Array N => A₀.indicator (fun U => HA p m U n A (X p m U n i)) U) :=
    (((measurable_HA_X_posFilt p m n A i).indicator hA₀).mono ((Swarming.Enl.posFilt_le_enlFilt p m) n) le_rfl).stronglyMeasurable
  have hpull : condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U : Array N => A₀.indicator (fun U => HA p m U n A (X p m U n i)) U)
      =ᵐ[arrayMeasure N] fun U => A₀.indicator (fun U => HA p m U n A (X p m U n i)) U :=
    Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable ((Swarming.Enl.enlFilt p m).le n) hstrong hN)
  have hdrift := enl_HA_drift_corr hp0 hp1 m n A i hA₀ hsub
  have hlast : (fun U : Array N => A₀.indicator (fun U => 1 + corr p m U n A i) U
        + A₀.indicator (fun U => HA p m U n A (X p m U n i)) U)
      = fun U => A₀.indicator
          (fun U => 1 + corr p m U n A i + HA p m U n A (X p m U n i)) U := by
    funext U
    by_cases hU : U ∈ A₀
    · simp only [Set.indicator_of_mem hU, Pi.add_apply]
    · simp only [Set.indicator_of_notMem hU, Pi.add_apply, add_zero]
  calc condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U => A₀.indicator (fun U => HA p m U n A (X p m U (n + 1) i)) U)
      =ᵐ[arrayMeasure N] condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator
              (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U
            + A₀.indicator (fun U => HA p m U n A (X p m U n i)) U) :=
        condExp_congr_ae (Filter.EventuallyEq.of_eq hsplit)
    _ =ᵐ[arrayMeasure N] condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator
              (fun U => HA p m U n A (X p m U (n + 1) i) - HA p m U n A (X p m U n i)) U)
        + condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator (fun U => HA p m U n A (X p m U n i)) U) :=
        condExp_add hS hN _
    _ =ᵐ[arrayMeasure N] (fun U => A₀.indicator (fun U => 1 + corr p m U n A i) U)
        + (fun U => A₀.indicator (fun U => HA p m U n A (X p m U n i)) U) :=
        hdrift.add hpull
    _ =ᵐ[arrayMeasure N] fun U => A₀.indicator
          (fun U => 1 + corr p m U n A i + HA p m U n A (X p m U n i)) U :=
        Filter.EventuallyEq.of_eq hlast

private theorem enl_indicator_Anext {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) {A₀ : Set (Array N)}
    (hA₀ : MeasurableSet[posFilt N p m n] A₀) (hsub : A₀ ⊆ {U | SepSet p m n I J U}) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (Anext p m n I J) U)
    =ᵐ[arrayMeasure N]
      fun U => A₀.indicator (fun U => 1 + Cavg p m n I J U + Anow p m n I J U) U := by
  classical
  have hprob := arrayMeasure_isProbabilityMeasure N
  haveI := hprob
  have hp : 1 / 2 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hsubi : ∀ i ∈ I, A₀ ⊆ {U | 0 ≤ X p m U n i} :=
    fun i _ U hU => (hsub hU).1 i
  have hper : ∀ i ∈ I, condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) i)) U)
      =ᵐ[arrayMeasure N] fun U => A₀.indicator
        (fun U => 1 + corr p m U n Jᶜ i + HA p m U n Jᶜ (X p m U n i)) U :=
    fun i hi => enl_indicator_HA_next hp0 hp1 m n Jᶜ i hA₀ (hsubi i hi)
  have hint : ∀ i ∈ I, Integrable (fun U : Array N =>
      A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) i)) U) (arrayMeasure N) :=
    fun i _ => (integrable_HA_X hp hp1' m n (n + 1) Jᶜ i).indicator (((posFilt N p m).le n) A₀ hA₀)
  have havg := enl_condExp_average (N := N) p m n I hI (f := fun i U =>
    A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) i)) U) hint
  calc condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U => A₀.indicator (Anext p m n I J) U)
      = condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => Swarming.Group.average I
            (fun i => A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) i)) U)) :=
        congrArg _ (indicator_average I A₀ (fun i U => HA p m U n Jᶜ (X p m U (n + 1) i)))
    _ =ᵐ[arrayMeasure N] (fun U => Swarming.Group.average I
          (fun i => condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
            (fun U => A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) i)) U) U)) := havg
    _ =ᵐ[arrayMeasure N] (fun U => Swarming.Group.average I
          (fun i => A₀.indicator
            (fun U => 1 + corr p m U n Jᶜ i + HA p m U n Jᶜ (X p m U n i)) U)) :=
        ae_average_congr I hper
    _ =ᵐ[arrayMeasure N] fun U => A₀.indicator
          (fun U => 1 + Cavg p m n I J U + Anow p m n I J U) U :=
        Filter.EventuallyEq.of_eq (indicator_average_add_eq p m n I J hI A₀)

private theorem enl_indicator_Mnext_ge {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m n : ℕ)
    (I J : Finset (Fin N)) (hJ : J.Nonempty) {A₀ : Set (Array N)}
    (hA₀ : MeasurableSet[posFilt N p m n] A₀) (hsub : A₀ ⊆ {U | SepSet p m n I J U}) :
    (fun U => A₀.indicator (Cmax p m n J hJ) U)
      ≤ᵐ[arrayMeasure N] condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U => A₀.indicator (Mnext p m n J hJ) U) := by
  classical
  have hprob := arrayMeasure_isProbabilityMeasure N
  haveI := hprob
  have hp : 1 / 2 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hsubj : ∀ j ∈ J, A₀ ⊆ {U | 0 ≤ X p m U n j} := fun j _ U hU => (hsub hU).1 j
  have hper : ∀ j ∈ J, condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) j)) U)
      =ᵐ[arrayMeasure N] fun U => A₀.indicator
        (fun U => 1 + corr p m U n Jᶜ j + HA p m U n Jᶜ (X p m U n j)) U :=
    fun j hj => enl_indicator_HA_next hp0 hp1 m n Jᶜ j hA₀ (hsubj j hj)
  have hint : ∀ j ∈ J, Integrable (fun U : Array N =>
      A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) j)) U) (arrayMeasure N) :=
    fun j _ => (integrable_HA_X hp hp1' m n (n + 1) Jᶜ j).indicator
      (((posFilt N p m).le n) A₀ hA₀)
  have hmeas : ∀ j ∈ J, Measurable (fun U : Array N =>
      A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) j)) U) :=
    fun j _ => (measurable_HA_random_site p m n Jᶜ (fun U => X p m U (n + 1) j)
      (measurable_X_ambient p m (n + 1) j) (n + 1)
      (fun U => SwarmM3.abs_X_le p m U (n + 1) j)).indicator
      (((posFilt N p m).le n) A₀ hA₀)
  have hintsup : Integrable (fun U : Array N =>
      J.sup' hJ (fun j => A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) j)) U))
      (arrayMeasure N) :=
    integrable_sup'_fun J hJ hint hmeas
  have hsup := enl_condExp_sup'_le (N := N) p m n J hJ hint hintsup
  have hLHS : (fun U => A₀.indicator (Cmax p m n J hJ) U)
      =ᵐ[arrayMeasure N] (fun U => J.sup' hJ (fun j =>
        condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) j)) U) U)) := by
    have h1 : (fun U => J.sup' hJ (fun j =>
        condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) j)) U) U))
        =ᵐ[arrayMeasure N] (fun U => J.sup' hJ (fun j => A₀.indicator
          (fun U => 1 + corr p m U n Jᶜ j + HA p m U n Jᶜ (X p m U n j)) U)) :=
      ae_sup'_congr J hJ hper
    have h2 : (fun U => J.sup' hJ (fun j => A₀.indicator
          (fun U => 1 + corr p m U n Jᶜ j + HA p m U n Jᶜ (X p m U n j)) U))
        = fun U => A₀.indicator (Cmax p m n J hJ) U :=
      (indicator_sup' J hJ A₀
        (fun j U => 1 + corr p m U n Jᶜ j + HA p m U n Jᶜ (X p m U n j))).symm
    exact (Filter.EventuallyEq.of_eq h2).symm.trans h1.symm
  have hRHS : condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => J.sup' hJ (fun j =>
        A₀.indicator (fun U => HA p m U n Jᶜ (X p m U (n + 1) j)) U))
      =ᵐ[arrayMeasure N] condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U => A₀.indicator (Mnext p m n J hJ) U) := by
    refine condExp_congr_ae (Filter.EventuallyEq.of_eq ?_)
    exact (indicator_sup' J hJ A₀ (fun j U => HA p m U n Jᶜ (X p m U (n + 1) j))).symm
  refine hLHS.le.trans ?_
  refine hsup.trans_eq ?_
  exact hRHS

private theorem enl_indicator_drift_le_cavg {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) (hJ : J.Nonempty)
    {A₀ : Set (Array N)} (hA₀ : MeasurableSet[posFilt N p m n] A₀)
    (hsub : A₀ ⊆ {U | SepSet p m n I J U}) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (fun U => Anext p m n I J U - Mnext p m n J hJ U
        - WA p m U n I J hI hJ) U)
    ≤ᵐ[arrayMeasure N] fun U => A₀.indicator (fun U => Cavg p m n I J U) U := by
  classical
  have hprob := arrayMeasure_isProbabilityMeasure N
  haveI := hprob
  have hp : 1 / 2 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hAn : Integrable (Anext p m n I J) (arrayMeasure N) := integrable_Anext hp hp1' m n I J
  have hMn : Integrable (Mnext p m n J hJ) (arrayMeasure N) := integrable_Mnext hp hp1' m n J hJ
  have hWA : Integrable (fun U => WA p m U n I J hI hJ) (arrayMeasure N) := by
    have h := (integrable_Anow hp hp1' m n I J).sub (integrable_Mnow hp hp1' m n J hJ)
    have heq : (fun U => WA p m U n I J hI hJ)
        = fun U => Anow p m n I J U - Mnow p m n J hJ U := funext fun U => WA_eq p m U n I J hI hJ
    rw [heq]
    exact h
  have hx : Integrable (fun U => A₀.indicator (Anext p m n I J) U) (arrayMeasure N) :=
    hAn.indicator (((posFilt N p m).le n) A₀ hA₀)
  have hy : Integrable (fun U => A₀.indicator (Mnext p m n J hJ) U) (arrayMeasure N) :=
    hMn.indicator (((posFilt N p m).le n) A₀ hA₀)
  have hz : Integrable (fun U => A₀.indicator (fun U => WA p m U n I J hI hJ) U) (arrayMeasure N) :=
    hWA.indicator (((posFilt N p m).le n) A₀ hA₀)
  -- the a.e. decomposition
  have h1 : condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (fun U => Anext p m n I J U - Mnext p m n J hJ U
        - WA p m U n I J hI hJ) U)
      =ᵐ[arrayMeasure N] (condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator (Anext p m n I J) U))
        - (condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator (Mnext p m n J hJ) U))
        - (condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
          (fun U => A₀.indicator (fun U => WA p m U n I J hI hJ) U)) := by
    refine (condExp_congr_ae (Filter.EventuallyEq.of_eq
      (indicator_triple_eq p m n I J hI hJ A₀))).trans ?_
    exact condExp_sub_sub (F := Swarming.Enl.enlFilt p m n) hx hy hz
  have h2 := enl_indicator_Anext hp0 hp1 m n I J hI hA₀ hsub
  have h3 := enl_indicator_Mnext_ge hp0 hp1 m n I J hJ hA₀ hsub
  have h4 : condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
        (fun U => A₀.indicator (fun U => WA p m U n I J hI hJ) U)
      =ᵐ[arrayMeasure N] fun U => A₀.indicator (fun U => WA p m U n I J hI hJ) U :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((Swarming.Enl.enlFilt p m).le n)
      (((measurable_WA_posFilt p m n I J hI hJ).indicator hA₀).mono ((Swarming.Enl.posFilt_le_enlFilt p m) n) le_rfl).stronglyMeasurable hz)
  have h5 : (fun U => A₀.indicator (fun U => 1 + Cavg p m n I J U + Anow p m n I J U) U
        - A₀.indicator (Cmax p m n J hJ) U
        - A₀.indicator (fun U => WA p m U n I J hI hJ) U)
      ≤ᵐ[arrayMeasure N] fun U => A₀.indicator (fun U => Cavg p m n I J U) U := by
    refine Filter.Eventually.of_forall fun U => ?_
    by_cases hU : U ∈ A₀
    · simp only [Set.indicator_of_mem hU]
      exact pointwise_key hp hp1' m n U I J hI hJ (hsub hU)
    · simp only [Set.indicator_of_notMem hU]
      norm_num
  exact le_of_ae_decomp h1 h2 h3 h4 h5

private theorem enl_indicator_WA_drift_le_cavg {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) (hJ : J.Nonempty)
    {A₀ : Set (Array N)} (hA₀ : MeasurableSet[posFilt N p m n] A₀)
    (hsub : A₀ ⊆ {U | SepSet p m n I J U}) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (fun U => WA p m U (n + 1) I J hI hJ
        - WA p m U n I J hI hJ) U)
    ≤ᵐ[arrayMeasure N] fun U => A₀.indicator (fun U => Cavg p m n I J U) U := by
  classical
  have hprob := arrayMeasure_isProbabilityMeasure N
  haveI := hprob
  have hp : 1 / 2 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hsplit := integrable_WA hp hp1' m (n + 1) I J hI hJ
  have hWa : Integrable (fun U => WA p m U n I J hI hJ) (arrayMeasure N) :=
    integrable_WA hp hp1' m n I J hI hJ
  have hAn : Integrable (Anext p m n I J) (arrayMeasure N) := integrable_Anext hp hp1' m n I J
  have hMn : Integrable (Mnext p m n J hJ) (arrayMeasure N) := integrable_Mnext hp hp1' m n J hJ
  have hint1 : Integrable (fun U => A₀.indicator (fun U => WA p m U (n + 1) I J hI hJ
      - WA p m U n I J hI hJ) U) (arrayMeasure N) :=
    (hsplit.sub hWa).indicator (((posFilt N p m).le n) A₀ hA₀)
  have hint2 : Integrable (fun U => A₀.indicator (fun U => Anext p m n I J U
      - Mnext p m n J hJ U - WA p m U n I J hI hJ) U) (arrayMeasure N) :=
    ((hAn.sub hMn).sub hWa).indicator (((posFilt N p m).le n) A₀ hA₀)
  exact (condExp_mono hint1 hint2 (indicator_WA_step_le hp hp1' m n I J hI hJ hsub)).trans
    (enl_indicator_drift_le_cavg hp0 hp1 m n I J hI hJ hA₀ hsub)

private theorem enl_indicator_WA_drift_le_zero {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (m n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) (hJ : J.Nonempty) (hid : Disjoint I J)
    {A₀ : Set (Array N)} (hA₀ : MeasurableSet[posFilt N p m n] A₀)
    (hsub : A₀ ⊆ {U | SepSet p m n I J U}) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => A₀.indicator (fun U => WA p m U (n + 1) I J hI hJ
        - WA p m U n I J hI hJ) U)
    ≤ᵐ[arrayMeasure N] 0 := by
  refine (enl_indicator_WA_drift_le_cavg hp0 hp1 m n I J hI hJ hA₀ hsub).trans ?_
  refine Filter.Eventually.of_forall fun U => ?_
  change A₀.indicator (fun U => Cavg p m n I J U) U ≤ (0 : ℝ)
  by_cases hU : U ∈ A₀
  · rw [Set.indicator_of_mem hU]
    exact cavg_nonpos (le_of_lt hp0) (le_of_lt hp1) m n U I J hI hid (hsub hU)
  · rw [Set.indicator_of_notMem hU]


-- Proposition group: conditional drift with the revealed uniforms included.
theorem separated_group_enlarged_strict (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) (hJ : J.Nonempty) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => ({U | Sep p m U n I J}).indicator
        (fun U => WA p m U (n + 1) I J hI hJ - WA p m U n I J hI hJ) U)
    ≤ᵐ[arrayMeasure N] fun U => ({U | Sep p m U n I J}).indicator
        (fun U => Cavg p m n I J U) U :=
  enl_indicator_WA_drift_le_cavg hp₀ hp₁ m n I J hI hJ
    (measurableSet_sepSet p m n I J) (fun _ h => h)

theorem separated_group_enlarged_drift (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (n : ℕ)
    (I J : Finset (Fin N)) (hI : I.Nonempty) (hJ : J.Nonempty) (hid : Disjoint I J) :
    condExp (Swarming.Enl.enlFilt p m n) (arrayMeasure N)
      (fun U => ({U | Sep p m U n I J}).indicator
        (fun U => WA p m U (n + 1) I J hI hJ - WA p m U n I J hI hJ) U)
    ≤ᵐ[arrayMeasure N] 0 :=
  enl_indicator_WA_drift_le_zero hp₀ hp₁ m n I J hI hJ hid
    (measurableSet_sepSet p m n I J) (fun _ h => h)

end EnlargedGroupDrift

section OccupationComparison

open Swarming.Trajectory Swarming.Enl Swarming.Enl.VdriftAssembly
open LocOccCarrier

-- Weight at x-1, including the prescribed value h(-1)=1.
noncomputable def previous_h (p : ℝ) (m : ℕ) {N : ℕ} (U : Array N) (j : Fin N)
    (x : ℕ) : ℝ :=
  if x = 0 then 1 else SwarmMarks.hof p (SwarmLogRatio.siteMarks p m U j) (x-1)

theorem previous_h_at_record (N m : ℕ) (p : ℝ) (U : Array N) (j : Fin N) (n : ℕ) :
    previous_h p m U j (runMax p m U j n).toNat = HprevAt p m n j U := by
  rw [runMax_eq_recVal]
  rfl

theorem correction_at_advance (N m : ℕ) (p ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hε : 0 < ε)
    (U : Array N) (i j : Fin N) (n : ℕ) :
    |Jcorr p m ε i j U n| ≤
      (50 / (ε * (1-aRec p m)^2)) *
      previous_h p m U j (runMax p m U j n).toNat ^ 2 *
      (if (runMax p m U j (n+1)).toNat = (runMax p m U j n).toNat+1 ∧
          runMax p m U j n < (trajectory p m U (n+1)).pos i then 1 else 0) := by
  let h := HprevAt p m n j U
  have hh : 1 ≤ h := one_le_HprevAt hp₀ hp₁ m n j U
  have ha₀ := zero_le_aRec hp₀ hp₁ m
  have ha₁ := aRec_lt_one hp₀ hp₁ m
  have hden : 0 < ε * (1-aRec p m)^2 := by positivity
  have hb₀ : 0 ≤ bRec p m n j U := LocOccEnd.bRec_nonneg hp₀ hp₁ m n j U
  have hb₁ : 0 ≤ bRec p m (n+1) j U := LocOccEnd.bRec_nonneg hp₀ hp₁ m (n+1) j U
  have h0 : bRec p m n j U ≤ 5*h := by
    change h+2 ≤ 5*h
    linarith
  have h1 : bRec p m (n+1) j U ≤ 5*h :=
    (SiteHMax.bRec_succ_le hp₀ hp₁ m n j U).trans (by linarith)
  by_cases he : (runMax p m U j (n+1)).toNat = (runMax p m U j n).toNat+1 ∧
      runMax p m U j n < (trajectory p m U (n+1)).pos i
  · rw [if_pos he, mul_one, previous_h_at_record]
    have hJ := SwarmOcc.J_abs_le ha₀ ha₁ hb₀ hb₁ hε
      ((trajectory p m U (n+1)).pos i-runMax p m U j n)
      ((trajectory p m U (n+1)).pos i-runMax p m U j (n+1))
    have hsq₀ := pow_le_pow_left₀ hb₀ h0 2
    have hsq₁ := pow_le_pow_left₀ hb₁ h1 2
    unfold Jcorr
    refine hJ.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [hsq₀,hsq₁]) hden.le
  · rw [if_neg he,mul_zero]
    have hn₀ := zero_le_runMax p m U j n
    have hn₁ := zero_le_runMax p m U j (n+1)
    have hmono := runMax_toNat_mono (p := p) (m := m) (U := U) (j := j) (Nat.le_succ n)
    have hstep := runMax_toNat_step (p := p) (m := m) (U := U) (j := j) n
    have hJ : Jcorr p m ε i j U n = 0 := by
      by_cases hsame : (runMax p m U j (n+1)).toNat = (runMax p m U j n).toNat
      · have hr : runMax p m U j (n+1) = runMax p m U j n := by
          have e := congrArg (fun x : ℕ => (x : ℤ)) hsame
          rwa [Int.toNat_of_nonneg hn₁, Int.toNat_of_nonneg hn₀] at e
        have hrec : recVal j (prefOf p m (n+1) U) = recVal j (prefOf p m n U) := by
          rwa [← runMax_eq_recVal, ← runMax_eq_recVal]
        have hb : bRec p m (n+1) j U = bRec p m n j U := by
          change HprevAt p m (n+1) j U + 2 = HprevAt p m n j U + 2
          unfold HprevAt
          rw [hrec]
        exact SwarmOcc.J_eq_zero_of hr hb
      · have hadv : (runMax p m U j (n+1)).toNat = (runMax p m U j n).toNat+1 :=
          le_antisymm hstep (Nat.succ_le_of_lt (lt_of_le_of_ne hmono (Ne.symm hsame)))
        have hx : (trajectory p m U (n+1)).pos i ≤ runMax p m U j n :=
          le_of_not_gt (fun h => he ⟨hadv,h⟩)
        have hr : runMax p m U j n ≤ runMax p m U j (n+1) := by
          have h := Int.ofNat_le.mpr hmono
          rwa [Int.toNat_of_nonneg hn₀, Int.toNat_of_nonneg hn₁] at h
        unfold Jcorr
        rw [LocOccEnd.Fcorr_eq_zero_of_nonpos _ _ _ (sub_nonpos.mpr (hx.trans hr)),
          LocOccEnd.Fcorr_eq_zero_of_nonpos _ _ _ (sub_nonpos.mpr hx)]
        ring
    rw [hJ,abs_zero]

-- Exact spatial summation limits in the occupation comparison.
theorem occupation_comparison (p : ℝ) (m : ℕ) (ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (i j : Fin N), i ≠ j →
      ∀ᵐ U ∂arrayMeasure N, ∀ s t : ℕ, s ≤ t →
        (∑ u ∈ Finset.Ico s t, SwarmOcc.occInd
          (fun n => (trajectory p m U n).pos i) (fun n => runMax p m U j n) u)
        ≤ Swarming.Enl.ProjLedger.Zproj p m ε i j t U
          - Swarming.Enl.ProjLedger.Zproj p m ε i j s U
          - (Swarming.Enl.ProjLedger.Qpl p m ε i j t U -
             Swarming.Enl.ProjLedger.Qpl p m ε i j s U)
          + ε * ((t : ℝ)-(s : ℝ))
          + C * ∑ x ∈ Finset.Ico (runMax p m U j s).toNat (runMax p m U i t).toNat,
              previous_h p m U j x ^ 2 := by
  classical
  let C := 50 / (ε * (1-aRec p m)^2)
  have ha := aRec_lt_one hp₀ hp₁ m
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N i j hij
  filter_upwards [LocOcc.ae_step_ledger_actual hp₀ hp₁ hm hij hε] with U hU
  intro s t hst
  let r (n : ℕ) := (runMax p m U j n).toNat
  let X (n : ℕ) := (trajectory p m U n).pos i
  let W := (runMax p m U i t).toNat
  let g (x : ℕ) := previous_h p m U j x ^ 2
  let S := (Finset.Ico s t).filter (fun n => r (n+1)=r n+1 ∧ runMax p m U j n < X (n+1))
  have hmono : Monotone r := fun a b hab => runMax_toNat_mono hab
  have hsup : S.image r ⊆ Finset.Ico (r s) W := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnt,hadv,hx⟩ := Finset.mem_filter.mp hn
    obtain ⟨hs,ht⟩ := Finset.mem_Ico.mp hnt
    refine Finset.mem_Ico.mpr ⟨hmono hs,?_⟩
    have hn : 0 ≤ runMax p m U j n := zero_le_runMax p m U j n
    have hW : X (n+1) ≤ (W : ℤ) := by
      have h := runMax_toNat_mono (p := p) (m := m) (U := U) (j := i)
        (show n+1 ≤ t by omega)
      have h' := Int.ofNat_le.mpr h
      rw [Int.toNat_of_nonneg (zero_le_runMax p m U i (n+1))] at h'
      exact (le_runMax p m U i (n+1)).trans h'
    have hh : (r n : ℤ) < (W : ℤ) := by
      change ((runMax p m U j n).toNat : ℤ) < _
      rw [Int.toNat_of_nonneg hn]
      exact hx.trans_le hW
    exact_mod_cast hh
  have hinj : ∀ a ∈ S, ∀ b ∈ S, r a = r b → a = b := by
    intro a ha b hb he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have h := hmono (show a+1 ≤ b by omega)
      have h' := (Finset.mem_filter.mp ha).2.1
      omega
    · have h := hmono (show b+1 ≤ a by omega)
      have h' := (Finset.mem_filter.mp hb).2.1
      omega
  have hJ : (∑ u ∈ Finset.Ico s t, Jcorr p m ε i j U u) ≤ C * ∑ x ∈ Finset.Ico (r s) W, g x := by
    calc
      _ ≤ ∑ u ∈ Finset.Ico s t, |Jcorr p m ε i j U u| :=
        Finset.sum_le_sum (fun u _ => le_abs_self _)
      _ ≤ ∑ u ∈ Finset.Ico s t, C * g (r u) *
          (if r (u+1)=r u+1 ∧ runMax p m U j u < X (u+1) then 1 else 0) :=
        Finset.sum_le_sum (fun u _ => correction_at_advance N m p ε hp₀ hp₁ hε U i j u)
      _ = C * ∑ u ∈ S, g (r u) := by
        rw [Finset.mul_sum]
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u hu
        split <;> simp_all
      _ = C * ∑ x ∈ S.image r, g x := by rw [Finset.sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsup (fun x _ _ => sq_nonneg _)) hC.le
  have h := LocOcc.window_le_of_step
    (occ := fun u => SwarmOcc.occInd (fun n => (trajectory p m U n).pos i)
      (fun n => runMax p m U j n) u)
    (J := fun u => Jcorr p m ε i j U u)
    (Z := fun n => Swarming.Enl.ProjLedger.Zproj p m ε i j n U)
    (Q := fun n => Swarming.Enl.ProjLedger.Qpl p m ε i j n U) hst hU
  change _ ≤ _ - _ - (_ - _) + ε*((t : ℝ)-(s : ℝ)) + C*∑ x ∈ Finset.Ico (r s) W, g x
  linarith only [h,hJ]

-- The conditional first differences of the potential.
theorem occupation_projected_weights (N m n : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (j : Fin N) (g : ℕ) :
    ∀ᵐ U ∂arrayMeasure N,
      (arrayMeasure N)[(fun V => SwarmMarks.hof p (SwarmLogRatio.siteMarks p m V j)
        ((recVal j (prefOf p m n V)).toNat + g)) | enlFilt p m n] U =
      (1 + aRec p m) / (1 - aRec p m) + aRec p m ^ g *
        ((arrayMeasure N)[(fun V => SwarmMarks.hof p (SwarmLogRatio.siteMarks p m V j)
          ((recVal j (prefOf p m n V)).toNat + 0)) | enlFilt p m n] U -
          (1 + aRec p m) / (1 - aRec p m)) := by
  filter_upwards [eRec_eq_condExp hp₀ hp₁ m (n := n) j g,
    eRec_eq_condExp hp₀ hp₁ m (n := n) j 0] with U hg h0
  rw [← hg, ← h0]
  exact eRec_closed_form p m n j (aRec_ne_one hp₀ hp₁ m) g U

-- The conditional potential at a site above the record.
theorem occupation_projected_potential (N m n : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (j : Fin N) (g : ℕ) :
    ∀ᵐ U ∂arrayMeasure N,
      projH p m j n U (recVal j (prefOf p m n U) + (g : ℤ)) =
        SwarmOcc.Hpot (siteH p m j U) (recVal j (prefOf p m n U)) +
          (g : ℝ) * ((1 + aRec p m) / (1 - aRec p m)) +
          (eRec p m n j 0 U - (1 + aRec p m) / (1 - aRec p m)) *
            ((1 - aRec p m ^ g) / (1 - aRec p m)) := by
  filter_upwards [ae_forall_projH_closed_form hp₀ hp₁ m (n := n) j] with U hU
  exact hU _ g rfl

theorem occupation_correction_bounds (p ε : ℝ) (m : ℕ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 1 ≤ b → ∀ g : ℤ,
      SwarmOcc.Fcorr (aRec p m) ε b g ≤ 0 ∧
      |SwarmOcc.Fcorr (aRec p m) ε b g| ≤ C * b ^ 2 ∧
      |SwarmOcc.Fcorr (aRec p m) ε b (g+1) -
        SwarmOcc.Fcorr (aRec p m) ε b g| ≤ 2 * b / (1 - aRec p m) := by
  have ha₀ := zero_le_aRec hp₀ hp₁ m
  have ha₁ := aRec_lt_one hp₀ hp₁ m
  refine ⟨(ε * (1-aRec p m)^2)⁻¹, by positivity, ?_⟩
  intro b hb g
  refine ⟨SwarmOcc.Fcorr_nonpos _ _ _ _, ?_,
    SwarmOcc.Fcorr_succ_sub_abs_le ha₀ ha₁ (zero_le_one.trans hb) hε g⟩
  rw [mul_comm, ← div_eq_mul_inv]
  exact SwarmOcc.Fcorr_abs_le ha₀ ha₁ (zero_le_one.trans hb) hε g

theorem occupation_conditional_drift (N m t : ℕ) (p ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (hε : 0 < ε)
    (i j : Fin N) (hij : i ≠ j) :
    (fun U : Array N => SwarmOcc.occInd
      (fun s => (trajectory p m U s).pos i) (fun s => runMax p m U j s) t - ε)
      ≤ᵐ[arrayMeasure N] (arrayMeasure N)[(fun U =>
        ProjLedger.Zproj p m ε i j (t+1) U -
        ProjLedger.Zproj p m ε i j t U + Jcorr p m ε i j U t) | enlFilt p m t] :=
  ProjLedger.proj_oneStep_Vdrift hp₀ hp₁ hm hij hε t

theorem occupation_martingale (N m : ℕ) (p ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hε : 0 < ε) (i j : Fin N) :
    Martingale (fun t (U : Array N) => ProjLedger.Qpl p m ε i j t U)
      (enlFilt p m) (arrayMeasure N) :=
  ProjLedger.martingale_Qpl hp₀ hp₁ m hε

theorem occupation_martingale_moments (N m : ℕ) (p ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (hε : 0 < ε) (i j : Fin N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      Integrable (fun U => (ProjLedger.Qpl p m ε i j (t+1) U -
        ProjLedger.Qpl p m ε i j t U)^2) (arrayMeasure N) ∧
      ∫ U, (ProjLedger.Qpl p m ε i j (t+1) U -
        ProjLedger.Qpl p m ε i j t U)^2 ∂(arrayMeasure N)
        ≤ C * Real.log ((t : ℝ)+2)^4 := by
  obtain ⟨C,hC,h⟩ := ProjectedBound.exists_optional_moment
    (N := N) hp₀ hp₁ hm (i := i) (j := j) hε
  have he (t : ℕ) (U : Array N) :
      ProjLedger.Qpl p m ε i j (t+1) U - ProjLedger.Qpl p m ε i j t U =
        ProjLedger.projInc p m ε i j t U := by
    simp only [ProjLedger.Qpl, Finset.sum_range_succ]
    ring
  exact ⟨C,hC,fun t => by simpa only [he] using h t⟩

theorem occupation_martingale_limit (N m : ℕ) (p ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (hε : 0 < ε) (i j : Fin N) :
    ∀ᵐ U ∂arrayMeasure N,
      Tendsto (fun t : ℕ => ProjLedger.Qpl p m ε i j t U / (t : ℝ)) atTop (nhds 0) := by
  obtain ⟨C,hC,h⟩ := ProjectedBound.exists_optional_moment
    (N := N) hp₀ hp₁ hm (i := i) (j := j) hε
  exact SwarmProjRes.Qpl_div_tendsto_zero hp₀ hp₁ m i j hε
    (fun t => (h t).1) (fun t => (h t).2)

-- General error coefficient in the potential estimate, obtained by scaling
-- the existing logarithmic bound rather than changing the comparison walk.
private theorem occupation_log_absorb {C c B D δ : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hB : 0 < B) (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop,
      C + (3 + c * Real.log ((T : ℝ)+2))^2 / B +
        (3 + c * Real.log ((T : ℝ)+2)) / D ≤ δ * (T : ℝ) := by
  let k : ℝ := 64 * δ
  have hk : 0 < k := by dsimp [k]; positivity
  have h := ProjVbound.eventually_absorb (C := C/k) (c := c)
    (B := B*k) (D := D*k) (div_nonneg hC hk.le) hc
      (mul_pos hB hk) (mul_pos hD hk)
  filter_upwards [h] with T hT
  have hh := mul_le_mul_of_nonneg_left hT hk.le
  have he (x : ℝ) : k * (C/k + x^2/(B*k) + x/(D*k)) =
      C + x^2/B + x/D := by field_simp
  rw [he] at hh
  dsimp only [k] at hh
  linarith

-- The absolute correction sum in the manuscript, with its exact endpoints.
theorem occupation_correction_sum (p : ℝ) (m : ℕ) (ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Array N) (i j : Fin N) (s t : ℕ), s ≤ t →
      (∑ u ∈ Finset.Ico s t, |Jcorr p m ε i j U u|)
        ≤ C * ∑ x ∈ Finset.Ico (runMax p m U j s).toNat (runMax p m U i t).toNat,
            previous_h p m U j x ^ 2 := by
  classical
  let C := 50 / (ε * (1-aRec p m)^2)
  have ha := aRec_lt_one hp₀ hp₁ m
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N U i j s t hst
  let r (n : ℕ) := (runMax p m U j n).toNat
  let X (n : ℕ) := (trajectory p m U n).pos i
  let W := (runMax p m U i t).toNat
  let g (x : ℕ) := previous_h p m U j x ^ 2
  let S := (Finset.Ico s t).filter (fun n => r (n+1)=r n+1 ∧ runMax p m U j n < X (n+1))
  have hmono : Monotone r := fun a b hab => runMax_toNat_mono hab
  have hsup : S.image r ⊆ Finset.Ico (r s) W := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnt,hadv,hx⟩ := Finset.mem_filter.mp hn
    obtain ⟨hs,ht⟩ := Finset.mem_Ico.mp hnt
    refine Finset.mem_Ico.mpr ⟨hmono hs,?_⟩
    have hn : 0 ≤ runMax p m U j n := zero_le_runMax p m U j n
    have hW : X (n+1) ≤ (W : ℤ) := by
      have h := runMax_toNat_mono (p := p) (m := m) (U := U) (j := i)
        (show n+1 ≤ t by omega)
      have h' := Int.ofNat_le.mpr h
      rw [Int.toNat_of_nonneg (zero_le_runMax p m U i (n+1))] at h'
      exact (le_runMax p m U i (n+1)).trans h'
    have hh : (r n : ℤ) < (W : ℤ) := by
      change ((runMax p m U j n).toNat : ℤ) < _
      rw [Int.toNat_of_nonneg hn]
      exact hx.trans_le hW
    exact_mod_cast hh
  have hinj : ∀ a ∈ S, ∀ b ∈ S, r a = r b → a = b := by
    intro a ha b hb he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have h := hmono (show a+1 ≤ b by omega)
      have h' := (Finset.mem_filter.mp ha).2.1
      omega
    · have h := hmono (show b+1 ≤ a by omega)
      have h' := (Finset.mem_filter.mp hb).2.1
      omega
  have hJ : (∑ u ∈ Finset.Ico s t, |Jcorr p m ε i j U u|) ≤ C * ∑ x ∈ Finset.Ico (r s) W, g x := by
    calc
      _ ≤ ∑ u ∈ Finset.Ico s t, C * g (r u) *
          (if r (u+1)=r u+1 ∧ runMax p m U j u < X (u+1) then 1 else 0) :=
        Finset.sum_le_sum (fun u _ => correction_at_advance N m p ε hp₀ hp₁ hε U i j u)
      _ = C * ∑ u ∈ S, g (r u) := by
        rw [Finset.mul_sum]
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u hu
        split <;> simp_all
      _ = C * ∑ x ∈ S.image r, g x := by rw [Finset.sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsup (fun x _ _ => sq_nonneg _)) hC.le
  exact hJ

open ProjVbound in
private theorem occupation_Z_budget {p : ℝ} (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) {m : ℕ} (hm : 2 ≤ m)
    {eps δ : ℝ} (hε : 0 < eps) (hδ : 0 < δ) (i j : Fin N) :
    ∀ᵐ U ∂(arrayMeasure N), ∃ N₀ : ℕ, ∀ T ≥ N₀,
      Swarming.Enl.Zproj p m eps i j U T
        ≤ vCoef p m * ((runMax p m U i T : ℤ) : ℝ) + δ * (T : ℝ) := by
  obtain ⟨c, hcpos, hU2⟩ := ZBudget.exists_log_bound_array (N := N) hp1 hp2 hm (j := j)
  have hD : (0 : ℝ) < 1 - aRec p m := one_sub_aRec_pos hp1 hp2 m
  have hB : 0 < eps * (1 - aRec p m) ^ 2 := by positivity
  filter_upwards [projH_pos_le_linear (p := p) hp1 hp2 hm i j, hU2] with U hproj hlog
  obtain ⟨R₀, hR₀⟩ := hproj
  set C : ℝ := ∑ x ∈ Finset.range R₀, rowProfile p m U j x with hCdef
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun x _ => le_trans zero_le_one (SwarmMarks.one_le_hof hp1.le hp2 _ x)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (occupation_log_absorb (C := C) (c := c) (B := eps * (1 - aRec p m) ^ 2) (D := 1 - aRec p m)
      hC hcpos.le hB hD hδ)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp
    (ZBudget.bRec_eventually_le (m := m) hp1 hp2 hcpos.le j U hlog)
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have hTT₁ : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTT₂ : T₂ ≤ T := le_trans (le_max_right _ _) hT
  set X : ℤ := (trajectory p m U T).pos i with hX
  set M : ℤ := runMax p m U i T with hM
  set b : ℝ := bRec p m T j U with hbdef
  have hb0 : 0 ≤ b := by
    have h3 := three_le_bRec hp1 hp2 m T j U
    rw [hbdef]; linarith
  have hcorr : - SwarmOcc.Fcorr (aRec p m) eps b ((X : ℤ) - runMax p m U j T)
      ≤ b ^ 2 / (eps * (1 - aRec p m) ^ 2) := by
    have h := SwarmOcc.Fcorr_abs_le (zero_le_aRec hp1 hp2 m) (aRec_lt_one hp1 hp2 m) hb0 hε
      ((X : ℤ) - runMax p m U j T)
    linarith [neg_le_of_abs_le h]
  have hZeq : Swarming.Enl.Zproj p m eps i j U T
      = projH p m j T U X - SwarmOcc.Fcorr (aRec p m) eps b ((X : ℤ) - runMax p m U j T) := by
    simp only [Swarming.Enl.Zproj, hX, hbdef]
  have hH := hR₀ T
  rw [← hX, ← hbdef] at hH
  have hbcap : b ≤ 3 + c * Real.log ((T : ℝ) + 2) := hT₂ T hTT₂
  have hlog0 : (0 : ℝ) ≤ Real.log ((T : ℝ) + 2) := by
    apply Real.log_nonneg
    have h0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    linarith
  have hs0 : (0 : ℝ) ≤ 3 + c * Real.log ((T : ℝ) + 2) := by
    have : (0 : ℝ) ≤ c * Real.log ((T : ℝ) + 2) := mul_nonneg hcpos.le hlog0
    linarith
  have hbsq : b ^ 2 / (eps * (1 - aRec p m) ^ 2)
      ≤ (3 + c * Real.log ((T : ℝ) + 2)) ^ 2 / (eps * (1 - aRec p m) ^ 2) := by
    apply div_le_div_of_nonneg_right _ hB.le
    nlinarith
  have hlin : b / (1 - aRec p m) ≤ (3 + c * Real.log ((T : ℝ) + 2)) / (1 - aRec p m) := by
    apply div_le_div_of_nonneg_right hbcap hD.le
  have habs := hT₁ T hTT₁
  have hXle : (X : ℝ) ≤ (M : ℝ) := by
    have h := Swarming.Trajectory.le_runMax p m U i T
    rw [hX, hM]
    exact_mod_cast h
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by
    have h : (0 : ℤ) ≤ M := by rw [hM]; exact zero_le_runMax p m U i T
    exact_mod_cast h
  have hmaxle : max 0 (X : ℝ) ≤ (M : ℝ) := by
    have h0M : max 0 (M : ℝ) = (M : ℝ) := max_eq_right hM0
    rw [← h0M]
    exact max_le_max le_rfl hXle
  have hcoef : vCoef p m * max 0 (X : ℝ) ≤ vCoef p m * (M : ℝ) :=
    mul_le_mul_of_nonneg_left hmaxle (vCoef_nonneg hp1 hp2 m)
  rw [hZeq]
  linarith

-- The uniform-in-N coefficient in the full occupation estimate.
open ProjVbound in
theorem occupation_uniform_bound (p : ℝ) (m : ℕ) (ε : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (i j : Fin N), i ≠ j →
      ∀ᵐ U ∂arrayMeasure N, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (∑ u ∈ Finset.range n, SwarmOcc.occInd
          (fun s => (trajectory p m U s).pos i) (fun s => runMax p m U j s) u) ≤
            C * (runMax p m U i n : ℝ) + ε * (n : ℝ) := by
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB,hocc⟩ := occupation_comparison p m δ hp₀ hp₁ hm hδ
  let K := |SwarmSpatialSq.Ksq p ((1-p)^(m-1))|+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨vCoef p m + B*(K+1), by
    have hv := vCoef_nonneg hp₀ hp₁ m
    positivity, ?_⟩
  intro N i j hij
  have hQ := occupation_martingale_limit N m p δ hp₀ hp₁ hm hδ i j
  have hZ := occupation_Z_budget (N := N) hp₀ hp₁ hm hδ hδ i j
  have heq : ∀ᵐ U ∂arrayMeasure N, ∀ n : ℕ,
      ProjLedger.Zproj p m δ i j n U = Swarming.Enl.Zproj p m δ i j U n :=
    ae_all_iff.mpr fun n =>
      (ProjLedgerBridge.Zproj_eq_optional_projection hp₀ hp₁ (m := m) n i j hδ).symm
  filter_upwards [hocc N i j hij, hQ, hZ, heq,
    SwarmSpatialSq.tendsto_hof_sq_average_array (N := N) hp₀ hp₁ hm,
    JBudgetActual.ae_runMax_eventually_ge_all (N := N) hp₀.le m] with U hU hq hz he hs hlev
  obtain ⟨nZ,hnZ⟩ := hz
  obtain ⟨nQ,hnQ⟩ := SwarmProjRes.tendsto_zero_div_eventually_lower hδ hq
  have hKlt : SwarmSpatialSq.Ksq p ((1-p)^(m-1)) < K :=
    lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  have havg : ∀ᶠ r : ℕ in atTop,
      (r : ℝ)⁻¹ * ∑ x ∈ Finset.range r,
        (SwarmMarks.hof p (SwarmLogRatio.siteMarks p m U j) x)^2 < K := by
    simpa only [SwarmLogRatio.siteMarksN] using (tendsto_order.1 (hs j)).2 K hKlt
  obtain ⟨R,hR⟩ := eventually_atTop.mp havg
  obtain ⟨nR,hnR⟩ := hlev i (max 1 R)
  let Z₀ := ProjLedger.Zproj p m δ i j 0 U
  let n₀ := max (max nZ nQ) (max nR ⌈|Z₀|/δ⌉₊)
  refine ⟨n₀,?_⟩
  intro n hn
  let r := (runMax p m U i n).toNat
  have hnz : nZ ≤ n := by dsimp [n₀] at hn; omega
  have hnq : nQ ≤ n := by dsimp [n₀] at hn; omega
  have hnr : nR ≤ n := by dsimp [n₀] at hn; omega
  have hr : max 1 R ≤ r := hnR n hnr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hmass := hR r (le_trans (le_max_right _ _) hr)
  rw [inv_mul_eq_div] at hmass
  have hsumb := (div_lt_iff₀ hrpos).mp hmass
  have hsumprev : (∑ x ∈ Finset.range r, previous_h p m U j x ^ 2) ≤
      1 + ∑ x ∈ Finset.range r, (SwarmMarks.hof p (SwarmLogRatio.siteMarks p m U j) x)^2 := by
    cases r with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [previous_h, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
        if_true, pow_two, mul_one, one_mul]
      rw [Finset.sum_range_succ]
      nlinarith [sq_nonneg (SwarmMarks.hof p (SwarmLogRatio.siteMarks p m U j) k)]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hprev : (∑ x ∈ Finset.range r, previous_h p m U j x ^ 2) ≤ (K+1)*(r : ℝ) := by
    linarith
  have hrcast : (r : ℝ) = (runMax p m U i n : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (zero_le_runMax p m U i n))
  have hZ₀ : -Z₀ ≤ δ*(n : ℝ) := by
    have hnceil : ⌈|Z₀|/δ⌉₊ ≤ n := by dsimp [n₀] at hn; omega
    have hceil := (Nat.le_ceil (|Z₀|/δ)).trans
      (show (↑⌈|Z₀|/δ⌉₊ : ℝ) ≤ (n : ℝ) by exact_mod_cast hnceil)
    have habs := (div_le_iff₀ hδ).mp hceil
    linarith [neg_le_abs Z₀]
  have hZbound := hnZ n hnz
  rw [← he n] at hZbound
  have hQbound := hnQ n hnq
  have hQzero : ProjLedger.Qpl p m δ i j 0 U = 0 := by simp [ProjLedger.Qpl]
  have hmain := hU 0 n (Nat.zero_le n)
  have hrzero : (runMax p m U j 0).toNat = 0 := by
    simp [runMax, trajectory]
  have hIco (k : ℕ) : Finset.Ico 0 k = Finset.range k := by
    ext x
    simp [Finset.mem_Ico]
  simp only [hrzero, hIco, hQzero, Nat.cast_zero, sub_zero] at hmain
  change -ProjLedger.Zproj p m δ i j 0 U ≤ _ at hZ₀
  have hfinal : δ * (n : ℝ) + δ * (n : ℝ) + δ * (n : ℝ) +
      δ * (n : ℝ) = ε * (n : ℝ) := by dsimp [δ]; ring
  have hmain' : (∑ u ∈ Finset.range n, SwarmOcc.occInd
      (fun s => (trajectory p m U s).pos i) (fun s => runMax p m U j s) u) ≤
        ProjLedger.Zproj p m δ i j n U - ProjLedger.Zproj p m δ i j 0 U -
          ProjLedger.Qpl p m δ i j n U + δ * (n : ℝ) +
          B * ∑ x ∈ Finset.range r, previous_h p m U j x ^ 2 := by
    simpa only [r] using hmain
  have hc : (vCoef p m + B*(K+1)) * (runMax p m U i n : ℝ) =
      vCoef p m * (runMax p m U i n : ℝ) +
        B * ((K+1) * (runMax p m U i n : ℝ)) := by ring
  have hsp' : B * (∑ x ∈ Finset.range r, previous_h p m U j x ^ 2) ≤
      B * ((K+1) * (runMax p m U i n : ℝ)) := by
    calc
      _ ≤ B * ((K+1) * (r : ℝ)) := mul_le_mul_of_nonneg_left hprev hB.le
      _ = _ := by rw [hrcast]
  rw [hc, ← hfinal]
  linarith only [hmain', hZbound, hQbound, hZ₀, hsp']

end OccupationComparison


section BilateralMoment

open Swarming Swarming.Model Swarming.Trajectory SwarmMarks

def backwardBlocks {N : ℕ} (m : ℕ) (z : ℤ) (U : Array N) (j : Fin N) :
    ℕ → Fin (m - 1) → ℝ :=
  fun x k => U (j, (z + 1 - (x : ℤ)), k.1 + 1)

/-- The actual sequence of marks read in decreasing site order. -/
noncomputable def backwardMarks {N : ℕ} (p : ℝ) (m : ℕ) (z : ℤ) (U : Array N) (j : Fin N) : ℕ → Bool :=
  fun x => decide (SiteMark p m U j (z + 1 - (x : ℤ)))

lemma backwardMark_iff_blocks {N : ℕ} (p : ℝ) (m : ℕ) (z : ℤ) (U : Array N) (j : Fin N)
    (x : ℕ) :
    SiteMark p m U j (z + 1 - (x : ℤ)) ↔ ∀ k : Fin (m - 1), p < backwardBlocks m z U j x k := by
  constructor
  · intro h k
    exact h (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro h k hk
    have hk' := Finset.mem_Icc.mp hk
    let l : Fin (m - 1) := ⟨k - 1, by omega⟩
    have hl := h l
    have hkl : l.1 + 1 = k := by dsimp [l]; omega
    simpa only [backwardBlocks, hkl] using hl

@[simp] lemma backwardMarks_eq_markB {N : ℕ} (p : ℝ) (m : ℕ) (z : ℤ) (U : Array N)
    (j : Fin N) (x : ℕ) :
    backwardMarks p m z U j x = SwarmMarks.markB (m - 1) p (backwardBlocks m z U j x) := by
  simp only [backwardMarks, SwarmMarks.markB, backwardMark_iff_blocks]

lemma measurable_backwardBlocks {N : ℕ} (m : ℕ) (z : ℤ) (j : Fin N) :
    Measurable (fun U : Array N => backwardBlocks m z U j) := by
  apply measurable_pi_lambda
  intro x
  apply measurable_pi_lambda
  intro k
  exact measurable_pi_apply _

lemma measurePreserving_backwardBlocks {N : ℕ} (m : ℕ) (z : ℤ) (j : Fin N) :
    MeasurePreserving (fun U : Array N => backwardBlocks m z U j) (arrayMeasure N)
      (Measure.infinitePi fun _ : ℕ => SwarmMarks.blockMeasure (m - 1)) := by
  let f : (Σ _ : ℕ, Fin (m - 1)) → Fin N × ℤ × ℕ :=
    fun c => (j, (z + 1 - (c.1 : ℤ)), c.2.1 + 1)
  have hf : Function.Injective f := by
    rintro ⟨x, k⟩ ⟨y, l⟩ h
    have hx : x = y := by
      have he := congrArg (fun c : Fin N × ℤ × ℕ => c.2.1) h
      dsimp [f] at he
      omega
    subst y
    simp_all [f, Prod.ext_iff, Fin.ext_iff]
  have hflat := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Fin N × ℤ × ℕ => uniform01) hf
  have hcurry := Measure.infinitePi_map_piCurry
    (fun (_ : ℕ) (_ : Fin (m - 1)) => uniform01)
  simp only [Measure.infinitePi_eq_pi] at hcurry
  have hflatm : Measurable (fun (U : Array N) (c : Σ _ : ℕ, Fin (m - 1)) => U (f c)) :=
    measurable_pi_lambda _ fun c => measurable_pi_apply (f c)
  refine ⟨measurable_backwardBlocks m z j, ?_⟩
  calc
    Measure.map (fun U : Array N => backwardBlocks m z U j) (arrayMeasure N) =
        Measure.map (MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin (m - 1)) => ℝ))
          (Measure.map (fun (U : Array N) (c : Σ _ : ℕ, Fin (m - 1)) => U (f c))
            (arrayMeasure N)) := by
      rw [Measure.map_map (MeasurableEquiv.piCurry _).measurable hflatm]
      rfl
    _ = Measure.map (MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin (m - 1)) => ℝ))
          (Measure.infinitePi fun _ : (Σ _ : ℕ, Fin (m - 1)) => uniform01) :=
      congrArg _ hflat
    _ = _ := hcurry



theorem measurePreserving_backwardMarks {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (z : ℤ) (j : Fin N) :
    MeasurePreserving (fun U : Array N => backwardMarks p m z U j) (arrayMeasure N)
      (SwarmMarks.markMeasure
        (SwarmMarks.boolMeasure ((1 - p) ^ (m - 1)))) := by
  have h := (SwarmLogRatio.measurePreserving_markTransform (m := m) hp0 hp1).comp
    (measurePreserving_backwardBlocks m z j)
  have heq : (fun U : Array N => backwardMarks p m z U j) =
      (fun U : Array N => (fun (ω : ℕ → Fin (m - 1) → ℝ) (x : ℕ) =>
        SwarmMarks.markB (m - 1) p (ω x)) (backwardBlocks m z U j)) := by
    funext U x
    exact backwardMarks_eq_markB p m z U j x
  rw [heq]
  exact h



-- The backward potential at integer z: 2 G - 1, with the marks read
-- in the order z,z-1,z-2,... (G starts at index 1).
noncomputable def hstar (p : ℝ) (m : ℕ) {N : ℕ} (U : Array N) (j : Fin N)
    (z : ℤ) : ℝ :=
  2 * Gsup p (backwardMarks p m z U j) 0 - 1

theorem backward_truncation_formula (p : ℝ) (ω : ℕ → Bool) (n x : ℕ) :
    Gtrunc p ω n x = 1 + ∑ l ∈ Finset.range n,
      ∏ k ∈ Finset.range (l+1), rhoOf p (ω (x+k)) := by
  induction n generalizing x with
  | zero => simp [Gtrunc]
  | succ n ih =>
      rw [Gtrunc_succ, ih]
      have he (l : ℕ) :
          (∏ k ∈ Finset.range (l+1+1), rhoOf p (ω (x+k))) =
            rhoOf p (ω x) * ∏ k ∈ Finset.range (l+1), rhoOf p (ω (x+1+k)) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero]
        rw [mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro k hk
        congr 2
        omega
      rw [Finset.sum_range_succ']
      simp only [he, ← Finset.mul_sum]
      have hone : (∏ k ∈ Finset.range 1, rhoOf p (ω (x+k))) = rhoOf p (ω x) := by simp
      rw [hone]
      ring

-- The finite backward sums are the truncations of the manuscript's series.
theorem hstar_truncation (N m : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (U : Array N) (j : Fin N) (z : ℤ) (n : ℕ) :
    2 * Gtrunc p (backwardMarks p m z U j) n 1 - 1 =
      1 + 2 * ∑ l ∈ Finset.range n, ∏ k ∈ Finset.range (l+1),
        (1 - omegaAt p m U j (z-(k : ℤ))) / omegaAt p m U j (z-(k : ℤ)) := by
  rw [backward_truncation_formula]
  have he (k : ℕ) : rhoOf p (backwardMarks p m z U j (1+k)) =
      (1 - omegaAt p m U j (z-(k : ℤ))) / omegaAt p m U j (z-(k : ℤ)) := by
    have h : z + 1 - ((1+k : ℕ) : ℤ) = z-(k : ℤ) := by push_cast; ring
    unfold backwardMarks
    rw [h]
    by_cases hmark : SiteMark p m U j (z-(k : ℤ))
    · simp [omegaAt, hmark, rhoOf]
    · norm_num [omegaAt, hmark, rhoOf]
  simp only [he]
  ring

-- Proposition spatial, with constants chosen before N.
theorem spatial_bilateral_exponential_moment (p : ℝ) (m : ℕ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (j : Fin N) (z : ℤ),
      (∀ᵐ U ∂arrayMeasure N,
        BddAbove (Set.range fun n => Gtrunc p (backwardMarks p m z U j) n 1)) ∧
      (∫⁻ U, ENNReal.ofReal (Real.exp (c * hstar p m U j z)) ∂arrayMeasure N)
        ≤ ENNReal.ofReal C := by
  let q := (1-p)^(m-1)
  have hq₀ : 0 < q := pow_pos (by linarith) _
  have hq₁ : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  obtain ⟨θ,hθ,hθ₁⟩ := exists_theta_paper hp₀ hp₁ hm
  let γ := (1-q)*Real.exp (2*θ)+q*((1-p)/p)*Real.exp (θ/p)
  have hγ₀ : 0 < γ := by
    have h1 := sub_pos.mpr hq₁
    have h2 : 0 ≤ (1-p)/p := by
      exact div_nonneg (by linarith) (by linarith)
    dsimp [γ]
    positivity
  have hγ₁ : γ < 1 := hθ₁
  let C := momConst p q θ γ * momConst p q θ γ
  refine ⟨θ/2,C,by positivity,?_ ,?_⟩
  · dsimp only [C]
    have h' : 0 < momConst p q θ γ := by
      unfold momConst
      have hnon : 0 ≤ q * Real.exp (θ/p) * (1-(1-p)/p) / (1-γ) := by
        have hr := rho_lt_one hp₀ hp₁
        positivity
      linarith [Real.exp_pos (3*θ)]
    positivity
  intro N j z
  have hp : 0 < p := by linarith
  let P := markMeasure (boolMeasure q)
  have hmap := measurePreserving_backwardMarks hp hp₁ m z j
  refine ⟨?_,?_⟩
  · exact hmap.quasiMeasurePreserving.ae
      ((bddAbove_range_Gtrunc_ae hp₀ hp₁ hq₀.le hq₁.le hθ hγ₀ hγ₁
        (show (1-q)*Real.exp (2*θ)+q*((1-p)/p)*Real.exp (θ/p) ≤ γ from le_rfl)).mono
        (fun ω hω => hω 0))
  · have hmeas : Measurable (fun ω : ℕ → Bool =>
        ENNReal.ofReal (Real.exp ((θ/2)*(2*Gsup p ω 0-1)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_const.mul (measurable_Gsup p 0)).sub measurable_const)))
    change (∫⁻ U, ENNReal.ofReal (Real.exp ((θ/2)*(2*Gsup p (backwardMarks p m z U j) 0-1))) ∂arrayMeasure N) ≤ _
    rw [hmap.lintegral_comp hmeas]
    refine (lintegral_mono (g := fun ω => ENNReal.ofReal (Real.exp (θ * (hof p ω 0 + Gsup p ω 0)))) (fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))).trans
      (lintegral_exp_hofGsup_le hp₀ hp₁ hq₀.le hq₁.le hθ hγ₀ hγ₁
        (show (1-q)*Real.exp (2*θ)+q*((1-p)/p)*Real.exp (θ/p) ≤ γ from le_rfl) 0)
    have hh := one_le_hof hp₀.le hp₁ ω 0
    nlinarith


-- The constants in the two exponential moment bounds are chosen jointly,
-- before N, as in the manuscript's spatial lemma.
theorem spatial_uniform_exponential_moments (p : ℝ) (m : ℕ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (j : Fin N),
      (∀ x : ℕ,
        (∫⁻ U, ENNReal.ofReal (Real.exp
          (c * (hof p (SwarmLogRatio.siteMarks p m U j) x +
            Gsup p (SwarmLogRatio.siteMarks p m U j) x))) ∂arrayMeasure N)
          ≤ ENNReal.ofReal (C/2)) ∧
      (∀ z : ℤ,
        (∫⁻ U, ENNReal.ofReal (Real.exp (c * hstar p m U j z)) ∂arrayMeasure N)
          ≤ ENNReal.ofReal (C/2)) := by
  let q := (1-p)^(m-1)
  have hq₀ : 0 < q := pow_pos (by linarith) _
  have hq₁ : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  obtain ⟨θ,hθ,hθ₁⟩ := exists_theta_paper hp₀ hp₁ hm
  let γ := (1-q)*Real.exp (2*θ)+q*((1-p)/p)*Real.exp (θ/p)
  have hγ₀ : 0 < γ := by
    have h1 := sub_pos.mpr hq₁
    have h2 : 0 ≤ (1-p)/p := div_nonneg (by linarith) (by linarith)
    dsimp [γ]
    positivity
  have hγ₁ : γ < 1 := hθ₁
  let K := momConst p q θ γ * momConst p q θ γ
  have hK : 0 < K := by
    dsimp only [K]
    have h' : 0 < momConst p q θ γ := by
      unfold momConst
      have hnon : 0 ≤ q * Real.exp (θ/p) * (1-(1-p)/p) / (1-γ) := by
        have hr := rho_lt_one hp₀ hp₁
        positivity
      linarith [Real.exp_pos (3*θ)]
    positivity
  refine ⟨θ/2,2*K,by positivity,by positivity,?_⟩
  intro N j
  have hp : 0 < p := by linarith
  have hγ : (1-q)*Real.exp (2*θ)+q*((1-p)/p)*Real.exp (θ/p) ≤ γ := le_rfl
  have hbdd := bddAbove_range_Gtrunc_ae hp₀ hp₁ hq₀.le hq₁.le hθ hγ₀ hγ₁ hγ
  have hC : 2*K/2 = K := by ring
  rw [hC]
  constructor
  · intro x
    have hmap := SwarmLogRatio.measurePreserving_siteMarks hp hp₁ m j
    have hmeas : Measurable (fun ω : ℕ → Bool =>
        ENNReal.ofReal (Real.exp ((θ/2)*(hof p ω x + Gsup p ω x)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_hof hp.ne' x).add (measurable_Gsup p x))))
    rw [hmap.lintegral_comp hmeas]
    refine (lintegral_mono_ae
      (g := fun ω => ENNReal.ofReal (Real.exp (θ*(hof p ω x + Gsup p ω x)))) ?_).trans
      (lintegral_exp_hofGsup_le hp₀ hp₁ hq₀.le hq₁.le hθ hγ₀ hγ₁ hγ x)
    filter_upwards [hbdd] with ω hω
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := one_le_hof hp₀.le hp₁ ω x
    have hg := one_le_Gsup hp₀ hp₁ ω x (hω x)
    nlinarith
  · intro z
    have hmap := measurePreserving_backwardMarks hp hp₁ m z j
    have hmeas : Measurable (fun ω : ℕ → Bool =>
        ENNReal.ofReal (Real.exp ((θ/2)*(2*Gsup p ω 0-1)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_const.mul (measurable_Gsup p 0)).sub measurable_const)))
    change (∫⁻ U, ENNReal.ofReal (Real.exp ((θ/2)*(2*Gsup p (backwardMarks p m z U j) 0-1))) ∂arrayMeasure N) ≤ _
    rw [hmap.lintegral_comp hmeas]
    refine (lintegral_mono
      (g := fun ω => ENNReal.ofReal (Real.exp (θ*(hof p ω 0 + Gsup p ω 0))))
      (fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))).trans
      (lintegral_exp_hofGsup_le hp₀ hp₁ hq₀.le hq₁.le hθ hγ₀ hγ₁ hγ 0)
    have hh := one_le_hof hp₀.le hp₁ ω 0
    nlinarith

-- Conversion of a finite nonnegative integral bound to an ordinary expectation.
private theorem real_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hn : ∀ U, 0 ≤ f U)
    (hb : (∫⁻ U, ENNReal.ofReal (f U) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ U, f U ∂μ) ≤ C := by
  have hnon : 0 ≤ᵐ[μ] f := Eventually.of_forall hn
  refine ⟨⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnon).mpr
      (hb.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnon hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal hC)

-- Both exponential moments are finite ordinary expectations, uniformly in N.
theorem spatial_uniform_real_exponential_moments (p : ℝ) (m : ℕ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (j : Fin N),
      (∀ x : ℕ,
        let f := fun U : Array N => Real.exp
          (c * (hof p (SwarmLogRatio.siteMarks p m U j) x +
            Gsup p (SwarmLogRatio.siteMarks p m U j) x))
        Integrable f (arrayMeasure N) ∧ (∫ U, f U ∂arrayMeasure N) ≤ C/2) ∧
      (∀ z : ℤ,
        let f := fun U : Array N => Real.exp (c * hstar p m U j z)
        Integrable f (arrayMeasure N) ∧ (∫ U, f U ∂arrayMeasure N) ≤ C/2) := by
  obtain ⟨c,C,hc,hC,h⟩ := spatial_uniform_exponential_moments p m hp₀ hp₁ hm
  refine ⟨c,C,hc,hC,?_⟩
  intro N j
  have hp : 0 < p := by linarith
  have hforward := (SwarmLogRatio.measurePreserving_siteMarks hp hp₁ m j).measurable
  constructor
  · intro x
    dsimp only
    have hf : Measurable (fun U : Array N => Real.exp
        (c * (hof p (SwarmLogRatio.siteMarks p m U j) x +
          Gsup p (SwarmLogRatio.siteMarks p m U j) x))) :=
      (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_hof hp.ne' x).add
          (measurable_Gsup p x)))).comp hforward
    exact real_integral_bound (arrayMeasure N) _ (C/2) (by positivity) hf
      (fun U => (Real.exp_pos _).le) ((h N j).1 x)
  · intro z
    dsimp only
    have hback := (measurePreserving_backwardMarks hp hp₁ m z j).measurable
    have hf : Measurable (fun U : Array N => Real.exp (c * hstar p m U j z)) := by
      unfold hstar
      exact (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_const.mul
          (measurable_Gsup p 0)).sub measurable_const))).comp hback
    exact real_integral_bound (arrayMeasure N) _ (C/2) (by positivity) hf
      (fun U => (Real.exp_pos _).le) ((h N j).2 z)

-- The explicit backward series converges to the potential used in the audit.
theorem hstar_series_convergence (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m)
    (j : Fin N) (z : ℤ) :
    ∀ᵐ U ∂arrayMeasure N,
      Tendsto (fun n : ℕ => 1 + 2 * ∑ l ∈ Finset.range n,
        ∏ k ∈ Finset.range (l+1),
          (1 - omegaAt p m U j (z-(k : ℤ))) / omegaAt p m U j (z-(k : ℤ)))
        atTop (nhds (hstar p m U j z)) := by
  obtain ⟨c,C,hc,hC,h⟩ := spatial_bilateral_exponential_moment p m hp₀ hp₁ hm
  have hp : 0 < p := by linarith
  filter_upwards [(h N j z).1] with U hU
  let ω := backwardMarks p m z U j
  have hlim : Tendsto (fun n : ℕ => Gtrunc p ω n 1) atTop (nhds (Gsup p ω 0)) :=
    tendsto_atTop_ciSup (monotone_Gtrunc hp₀ hp₁ ω 0) hU
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hlim' : Tendsto (fun n : ℕ => 2 * Gtrunc p ω n 1 - 1)
      atTop (nhds (hstar p m U j z)) := (htwo.mul hlim).sub hone
  have he : (fun n : ℕ => 2 * Gtrunc p ω n 1 - 1) =
      (fun n : ℕ => 1 + 2 * ∑ l ∈ Finset.range n,
        ∏ k ∈ Finset.range (l+1),
          (1 - omegaAt p m U j (z-(k : ℤ))) / omegaAt p m U j (z-(k : ℤ))) :=
    funext (fun n => hstar_truncation N m p hp hp₁ U j z n)
  rwa [he] at hlim'

end BilateralMoment


section GeneralRecordAverage

-- Integrate the probabilities of the level sets of bounded observations.
private theorem bounded_reward_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℕ → Ω → ℝ) (hf : ∀ r, Measurable (f r))
    (h₀ : ∀ r U, 0 ≤ f r U) (h₁ : ∀ r U, f r U ≤ 1)
    (hν₀ : ∀ᵐ x ∂ν, 0 ≤ x) (hν₁ : ∀ᵐ x ∂ν, x ≤ 1)
    (h : ∀ y : ℝ, Tendsto (fun r => μ.real {U | y ≤ f r U})
      atTop (nhds (ν.real (Ici y)))) :
    Tendsto (fun r => ∫ U, f r U ∂μ) atTop (nhds (∫ x, x ∂ν)) := by
  let vol01 := (volume : Measure ℝ).restrict (Ioc 0 1)
  let _ : IsFiniteMeasure vol01 := isFiniteMeasure_restrict.mpr (by simp)
  have hi (r : ℕ) : Integrable (f r) μ :=
    Integrable.of_bound (hf r).aestronglyMeasurable 1
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs, abs_of_nonneg (h₀ r U)]; exact h₁ r U)
  have hνi : Integrable (fun x : ℝ => x) ν := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
    filter_upwards [hν₀,hν₁] with x hx₀ hx₁
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx₀] using hx₁
  have hmeas (r : ℕ) : Measurable (fun y : ℝ => μ.real {U | y ≤ f r U}) := by
    apply Antitone.measurable
    intro y z hyz
    exact measureReal_mono (fun U hU => hyz.trans hU) (measure_ne_top μ _)
  have hc (r : ℕ) : (∫ U, f r U ∂μ) = ∫ y, μ.real {U | y ≤ f r U} ∂vol01 :=
    (hi r).integral_eq_integral_Ioc_meas_le (Eventually.of_forall (h₀ r))
      (Eventually.of_forall (h₁ r))
  have hcν : (∫ x, x ∂ν) = ∫ y, ν.real (Ici y) ∂vol01 :=
    hνi.integral_eq_integral_Ioc_meas_le hν₀ hν₁
  simp_rw [hc,hcν]
  exact tendsto_integral_of_dominated_convergence (μ := vol01) (fun _ => (1 : ℝ))
    (fun r => (hmeas r).aestronglyMeasurable) (integrable_const 1)
    (fun r => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
    (Eventually.of_forall h)

-- Lemma record-average, in the stronger form of convergence at individual
-- record levels. The shift identity expresses the use of the same function
-- of each translated record interval.
theorem record_reward_average (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (f : ℕ → RegenPath.Path N → ℝ) (hf : ∀ r, Measurable (f r))
    (h₀ : ∀ r X, 0 ≤ f r X) (h₁ : ∀ r X, f r X ≤ 1)
    (hshift : ∀ {X : RegenPath.Path N} {t d : ℕ}, SwarmChain.pathRec t (d : ℤ) X →
      ∀ r, f r (SwarmChain.pathRel t (d : ℤ) X) = f (d+r) X) :
    let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
    let D := firstLevel (N := N) p m
    let b := ∫⁻ U, (D U : ℝ≥0∞) ∂μ
    Tendsto (fun r => ∫ U, f r (posPath p m U) ∂arrayMeasure N) atTop
      (nhds ((∫⁻ U, ∑ r ∈ Finset.range (D U), ENNReal.ofReal (f r (posPath p m U)) ∂μ).toReal / b.toReal)) := by
  dsimp only
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let _ : IsProbabilityMeasure μ := SwarmFB.seedCond_isProbabilityMeasure
    (SwarmSeed.strictPos_measure_ne_zero hp₀ hp₁ hm hN)
  let D := firstLevel (N := N) p m
  let b := ∫⁻ U, (D U : ℝ≥0∞) ∂μ
  let Y (r : ℕ) (U : Array N) := f r (posPath p m U)
  let A (r : ℕ) := {U : Array N | r < D U}
  let κ := Measure.sum (fun r : ℕ => (μ.restrict (A r)).map (Y r))
  let ν := b⁻¹ • κ
  have hD : Measurable D := measurable_firstLevel p m
  have hA (r : ℕ) : MeasurableSet (A r) := measurableSet_Ioi.preimage hD
  have hY (r : ℕ) : Measurable (Y r) := (hf r).comp (measurable_posPath p m N)
  have hb₀ : 0 < b.toReal := (tendsto_record_duration_tail_occupation hp₀ hp₁ hm hN 0).1
  have hb : b ≠ ∞ := (tendsto_record_duration_tail_occupation hp₀ hp₁ hm hN 0).2.1
  have hκ (B : Set ℝ) (hB : MeasurableSet B) :
      κ B = ∑' r : ℕ, μ {U | r < D U ∧ Y r U ∈ B} := by
    dsimp only [κ]
    rw [Measure.sum_apply _ hB]
    apply tsum_congr
    intro r
    rw [Measure.map_apply (hY r) hB, Measure.restrict_apply (hY r hB), Set.inter_comm]
    rfl
  have htotal : κ univ = b := by
    rw [hκ univ MeasurableSet.univ]
    have he := tsum_measure_before_eq_lintegral_count μ hD
      (fun _ => (univ : Set (Array N))) (fun _ => MeasurableSet.univ)
    simpa only [Set.mem_univ, and_true, Set.indicator_univ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] using he
  let _ : IsProbabilityMeasure ν := ⟨by
    change (b⁻¹ • κ) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,htotal,ENNReal.inv_mul_cancel
      (fun h => by simp [h] at hb₀) hb]⟩
  have hνapp (B : Set ℝ) (hB : MeasurableSet B) :
      ν.real B = (∑' r : ℕ, μ.real {U | r < D U ∧ Y r U ∈ B}) / b.toReal := by
    change ((b⁻¹ • κ).real B) = _
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul, hκ B hB,
      ENNReal.toReal_mul,ENNReal.toReal_inv, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top μ _),
      div_eq_mul_inv,mul_comm]
    rfl
  have hνzero (B : Set ℝ) (hB : MeasurableSet B)
      (hB' : ∀ r U, Y r U ∉ B) : ν B = 0 := by
    change (b⁻¹ • κ) B = 0
    rw [Measure.smul_apply,smul_eq_mul,hκ B hB]
    have he (r : ℕ) : {U | r < D U ∧ Y r U ∈ B} = ∅ := by
      ext U
      simp [hB' r U]
    simp [he]
  have hν₀ : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff]
    simpa only [not_le, Set.Iio] using
      hνzero (Iio 0) measurableSet_Iio (fun r U h => not_lt_of_ge (h₀ r _) h)
  have hν₁ : ∀ᵐ x ∂ν, x ≤ 1 := by
    rw [ae_iff]
    simpa only [not_le, Set.Ioi] using
      hνzero (Ioi 1) measurableSet_Ioi (fun r U h => not_lt_of_ge (h₁ r _) h)
  have hprob (y : ℝ) : Tendsto (fun r => (arrayMeasure N).real {U | y ≤ Y r U})
      atTop (nhds (ν.real (Ici y))) := by
    rw [hνapp (Ici y) measurableSet_Ici]
    exact (tendsto_record_event_occupation hp₀ hp₁ hm hN
      (fun r => {X | y ≤ f r X}) (fun r => measurableSet_Ici.preimage (hf r))
      (fun hr r => by simp only [Set.mem_ofPred_eq,hshift hr r])).2.2
  have hlim := bounded_reward_tendsto (arrayMeasure N) ν Y hY
    (fun r U => h₀ r _) (fun r U => h₁ r _) hν₀ hν₁ hprob
  have hi : (∫ x : ℝ, x ∂ν) =
      (∫⁻ U, ∑ r ∈ Finset.range (D U), ENNReal.ofReal (Y r U) ∂μ).toReal / b.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hν₀ measurable_id.aestronglyMeasurable]
    change (∫⁻ x : ℝ, ENNReal.ofReal x ∂(b⁻¹ • κ)).toReal = _
    rw [lintegral_smul_measure,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
    congr 1
    have he : (∫⁻ x : ℝ, ENNReal.ofReal x ∂κ) =
        ∫⁻ U, ∑ r ∈ Finset.range (D U), ENNReal.ofReal (Y r U) ∂μ := by
      dsimp only [κ]
      rw [lintegral_sum_measure]
      have hterm (r : ℕ) :
          (∫⁻ x : ℝ, ENNReal.ofReal x ∂((μ.restrict (A r)).map (Y r))) =
            ∫⁻ U, (A r).indicator (fun U => ENNReal.ofReal (Y r U)) U ∂μ := by
        rw [lintegral_map ENNReal.measurable_ofReal (hY r), lintegral_indicator (hA r)]
      simp_rw [hterm]
      have hm (r : ℕ) : AEMeasurable ((A r).indicator
          (fun U => ENNReal.ofReal (Y r U))) μ := by
        exact ((ENNReal.measurable_ofReal.comp (hY r)).indicator (hA r)).aemeasurable
      rw [← lintegral_tsum hm]
      apply lintegral_congr
      intro U
      rw [tsum_eq_sum (s := Finset.range (D U))]
      · apply Finset.sum_congr rfl
        intro r hr
        exact Set.indicator_of_mem (show U ∈ A r from Finset.mem_range.mp hr) _
      · intro r hr
        have hnot : U ∉ A r := fun h => hr (Finset.mem_range.mpr h)
        exact Set.indicator_of_notMem hnot (fun U : Array N => ENNReal.ofReal (Y r U))
    rw [he]
  rw [hi] at hlim
  exact hlim


-- Lemma record-average: the manuscript's Cesaro identity, in terms of
-- ordinary expectations, with integrability of the cycle reward.
theorem record_reward_cesaro (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (f : ℕ → RegenPath.Path N → ℝ) (hf : ∀ r, Measurable (f r))
    (h₀ : ∀ r X, 0 ≤ f r X) (h₁ : ∀ r X, f r X ≤ 1)
    (hshift : ∀ {X : RegenPath.Path N} {t d : ℕ}, SwarmChain.pathRec t (d : ℤ) X →
      ∀ r, f r (SwarmChain.pathRel t (d : ℤ) X) = f (d+r) X) :
    let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
    let D := firstLevel (N := N) p m
    let F := fun U => ∑ r ∈ Finset.range (D U), f r (posPath p m U)
    let v := fun r => ∫ U, f r (posPath p m U) ∂arrayMeasure N
    let a := (∫ U, F U ∂μ) / (∫ U, (D U : ℝ) ∂μ)
    Integrable F μ ∧
      Tendsto (fun R : ℕ => (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, v r)
        atTop (nhds a) ∧ a ≤ limsup v atTop := by
  dsimp only
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let D := firstLevel (N := N) p m
  let Y (r : ℕ) (U : Array N) := f r (posPath p m U)
  let F (U : Array N) := ∑ r ∈ Finset.range (D U), Y r U
  let v (r : ℕ) := ∫ U, Y r U ∂arrayMeasure N
  let a := (∫ U, F U ∂μ) / (∫ U, (D U : ℝ) ∂μ)
  have hD : Measurable D := measurable_firstLevel p m
  have hY (r : ℕ) : Measurable (Y r) := (hf r).comp (measurable_posPath p m N)
  have hF : Measurable F := by
    let G : Array N × ℕ → ℝ := fun q => ∑ r ∈ Finset.range q.2, Y r q.1
    have hG : Measurable G := measurable_from_prod_countable_left fun k =>
      Finset.measurable_sum (Finset.range k) (fun r _ => hY r)
    exact hG.comp (measurable_id.prodMk hD)
  have hF₀ (U : Array N) : 0 ≤ F U :=
    Finset.sum_nonneg (fun r _ => h₀ r _)
  have hF₁ (U : Array N) : F U ≤ (D U : ℝ) := by
    calc
      F U ≤ ∑ r ∈ Finset.range (D U), (1 : ℝ) :=
        Finset.sum_le_sum (fun r _ => h₁ r _)
      _ = (D U : ℝ) := by simp
  have hiD : Integrable (fun U => (D U : ℝ)) μ :=
    (regeneration_basic N m p hN hm hp₀ hp₁).2.2.2.1
  have hiF : Integrable F μ := hiD.mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ U)]
      exact hF₁ U)
  have hDint : (∫ U, (D U : ℝ) ∂μ) =
      (∫⁻ U, (D U : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun U => Nat.cast_nonneg (α := ℝ) (D U)))
      hiD.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun U => ENNReal.ofReal_natCast (D U)
  have hFint : (∫ U, F U ∂μ) =
      (∫⁻ U, ∑ r ∈ Finset.range (D U), ENNReal.ofReal (Y r U) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF₀)
      hF.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun U => ENNReal.ofReal_sum_of_nonneg (fun r _ => h₀ r _)
  have hlim : Tendsto v atTop (nhds a) := by
    dsimp only [a]
    rw [hDint,hFint]
    exact record_reward_average N m p hN hm hp₀ hp₁ f hf h₀ h₁ hshift
  exact ⟨hiF, hlim.cesaro, (hlim.limsup_eq).ge⟩

end GeneralRecordAverage


section IteratedRegeneration

open ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

-- The contents of each successive block are read from the translated future.
def successiveBlock (F : Ω → S) (R : Ω → Ω) : ℕ → Ω → S
  | 0 => F
  | n+1 => fun U => successiveBlock F R n (R U)

private theorem measurable_successiveBlock (F : Ω → S) (R : Ω → Ω)
    (hF : Measurable F) (hR : Measurable R) (n : ℕ) :
    Measurable (successiveBlock F R n) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact ih.comp hR

-- One block and the translated future are independent, with the future
-- having the original conditioned path law.
private theorem successiveBlock_product_initial
    (F : Ω → S) (R : Ω → Ω) (hF : Measurable F) (hR : Measurable R)
    (h : ∀ A : Set S, ∀ B : Set Ω, MeasurableSet A → MeasurableSet B →
      μ (F ⁻¹' A ∩ R ⁻¹' B) = μ (F ⁻¹' A) * μ B)
    (t : ℕ → Set S) (ht : ∀ i, MeasurableSet (t i)) (n : ℕ) :
    μ (⋂ i ∈ Finset.range n, successiveBlock F R i ⁻¹' t i) =
      ∏ i ∈ Finset.range n, μ (F ⁻¹' t i) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    let B := ⋂ i ∈ Finset.range n, successiveBlock F R i ⁻¹' t (i+1)
    have hB : MeasurableSet B := by
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (measurable_successiveBlock F R hF hR i) (ht (i+1))
    have he : (⋂ i ∈ Finset.range (n+1), successiveBlock F R i ⁻¹' t i) =
        F ⁻¹' t 0 ∩ R ⁻¹' B := by
      ext U
      simp only [mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage, B]
      constructor
      · intro hh
        exact ⟨hh 0 (by omega), fun i hi => hh (i+1) (by omega)⟩
      · rintro ⟨hzero, hnext⟩ i hi
        cases i with
        | zero => exact hzero
        | succ j => exact hnext j (by omega)
    rw [he, h (t 0) B (ht 0) hB]
    change μ (F ⁻¹' t 0) * μ (⋂ i ∈ Finset.range n, successiveBlock F R i ⁻¹' t (i+1)) = _
    rw [ih (fun i => t (i+1)) (fun i => ht (i+1)), Finset.prod_range_succ']
    exact mul_comm _ _

private theorem iterated_block_product {Z : ℕ → Ω → S} {Q : Measure S} [IsProbabilityMeasure Q]
    (h : ∀ (t : ℕ → Set S), (∀ i, MeasurableSet (t i)) → ∀ n,
      μ (⋂ i ∈ Finset.range n, Z i ⁻¹' t i) = ∏ i ∈ Finset.range n, Q (t i)) (s : Finset ℕ) (t : ℕ → Set S) (ht : ∀ i, MeasurableSet (t i)) :
    μ (⋂ i ∈ s, Z i ⁻¹' t i) = ∏ i ∈ s, Q (t i) := by
  classical
  set n := s.sup id + 1 with hn
  have hsub : s ⊆ Finset.range n := by
    intro i hi
    simp only [Finset.mem_range, hn]
    have hle := Finset.le_sup (f := id) hi
    simp only [id] at hle
    omega
  set t' : ℕ → Set S := fun i => if i ∈ s then t i else univ with ht'def
  have ht' : ∀ i, MeasurableSet (t' i) := by
    intro i
    by_cases hi : i ∈ s
    · simp only [t', hi, if_true]
      exact ht i
    · simp only [t', hi, if_false]
      exact MeasurableSet.univ
  have hset : (⋂ i ∈ Finset.range n, Z i ⁻¹' t' i) = ⋂ i ∈ s, Z i ⁻¹' t i := by
    ext ω
    simp only [mem_iInter, Finset.mem_range]
    constructor
    · intro hh i hi
      have h1 := hh i (Finset.mem_range.mp (hsub hi))
      simpa only [t', hi, if_true] using h1
    · intro hh i hi
      by_cases his : i ∈ s
      · simpa only [t', his, if_true] using hh i his
      · simp only [t', his, if_false, mem_preimage, mem_univ]
  have hprod1 : ∏ i ∈ Finset.range n, Q (t' i) = ∏ i ∈ s, Q (t' i) := by
    refine (Finset.prod_subset (s₁ := s) (s₂ := Finset.range n) ?_ ?_).symm
    · intro i hi
      simpa using hsub hi
    · intro i _ his
      simp only [t', his, if_false]
      exact measure_univ
  have hprod2 : ∏ i ∈ s, Q (t' i) = ∏ i ∈ s, Q (t i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [t', hi, if_true]
  rw [← hset, h t' ht' n, hprod1, hprod2]



-- The iteration of the one-block factorisation proves mutual independence
-- and the common law of all successive finite path segments.
theorem successive_blocks_iid
    (F : Ω → S) (R : Ω → Ω) (hF : Measurable F) (hR : Measurable R)
    (h : ∀ A : Set S, ∀ B : Set Ω, MeasurableSet A → MeasurableSet B →
      μ (F ⁻¹' A ∩ R ⁻¹' B) = μ (F ⁻¹' A) * μ B) :
    iIndepFun (successiveBlock F R) μ ∧
      ∀ n, μ.map (successiveBlock F R n) = μ.map F := by
  let Q := μ.map F
  let _ : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hinit (t : ℕ → Set S) (ht : ∀ i, MeasurableSet (t i)) (n : ℕ) :
      μ (⋂ i ∈ Finset.range n, successiveBlock F R i ⁻¹' t i) =
        ∏ i ∈ Finset.range n, Q (t i) := by
    rw [successiveBlock_product_initial F R hF hR h t ht]
    exact Finset.prod_congr rfl fun i _ => (Measure.map_apply hF (ht i)).symm
  have hfinite (s : Finset ℕ) (t : ℕ → Set S) (ht : ∀ i, MeasurableSet (t i)) :=
    iterated_block_product (μ := μ) (Q := Q) hinit s t ht
  have hmarg (n : ℕ) : μ.map (successiveBlock F R n) = Q := by
    refine Measure.ext fun C hC => ?_
    rw [Measure.map_apply (measurable_successiveBlock F R hF hR n) hC]
    have hkey := hfinite {n} (fun i => if i = n then C else univ) (fun i => by
      split_ifs
      · exact hC
      · exact MeasurableSet.univ)
    simpa using hkey
  refine ⟨?_, hmarg⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  classical
  let t (i : ℕ) := if i ∈ s then sets i else univ
  have ht (i : ℕ) : MeasurableSet (t i) := by
    by_cases hi : i ∈ s
    · simpa only [t, if_pos hi] using hs i hi
    · simp [t, hi]
  have he : (⋂ i ∈ s, successiveBlock F R i ⁻¹' sets i) =
      ⋂ i ∈ s, successiveBlock F R i ⁻¹' t i := by
    refine iInter_congr (fun i => iInter_congr (fun hi => ?_))
    simp [t, hi]
  rw [he, hfinite s t ht]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  change Q (if i ∈ s then sets i else univ) = _
  rw [if_pos hi, ← hmarg i, Measure.map_apply (measurable_successiveBlock F R hF hR i) (hs i hi)]

end IteratedRegeneration


section ActualRegenerationPaths

open ProbabilityTheory RawInitialPathLaw SwarmRawTimeStrictSum SwarmSeg

-- A finite path is represented by its level, duration, and the path stopped
-- at that duration. No positions after the regeneration enter this object.
noncomputable def regenerationPathTime {N : ℕ} (X : RegenPath.Path N) : ℕ :=
  (RegenPath.tau X (SwarmChainRegen.firstRegenLevel X : ℤ)).toNat

noncomputable def regenerationPathBlock {N : ℕ} (X : RegenPath.Path N) :
    ℕ × ℕ × RegenPath.Path N :=
  (SwarmChainRegen.firstRegenLevel X, regenerationPathTime X,
    fun n => X (min n (regenerationPathTime X)))

noncomputable def regenerationPathFuture {N : ℕ} (X : RegenPath.Path N) : RegenPath.Path N :=
  fun n i => X (regenerationPathTime X + n) i -
    (SwarmChainRegen.firstRegenLevel X : ℤ)

private theorem measurable_regenerationPathTime (N : ℕ) :
    Measurable (regenerationPathTime (N := N)) := by
  let F : RegenPath.Path N × ℕ → ℕ∞ :=
    fun q => RegenPath.tau q.1 (q.2 : ℤ)
  have hF : Measurable F := measurable_from_prod_countable_left fun d =>
    measurable_tau_fixed (N := N) (d : ℤ)
  exact (measurable_of_countable (fun e : ℕ∞ => e.toNat)).comp
    (hF.comp (measurable_id.prodMk SwarmChainRegen.measurable_firstRegenLevel))

private theorem measurable_regenerationPathBlock (N : ℕ) :
    Measurable (regenerationPathBlock (N := N)) := by
  have hT := measurable_regenerationPathTime N
  have hP : Measurable (fun X : RegenPath.Path N =>
      fun n => X (min n (regenerationPathTime X))) := by
    apply measurable_pi_lambda
    intro n
    let G : RegenPath.Path N × ℕ → Fin N → ℤ := fun q => q.1 (min n q.2)
    have hG : Measurable G := measurable_from_prod_countable_left fun t =>
      measurable_pi_apply (min n t)
    exact hG.comp (measurable_id.prodMk hT)
  exact SwarmChainRegen.measurable_firstRegenLevel.prodMk (hT.prodMk hP)

private theorem measurable_regenerationPathFuture (N : ℕ) :
    Measurable (regenerationPathFuture (N := N)) := by
  refine measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun i => ?_
  let G : RegenPath.Path N × ℕ → ℤ := fun q => q.1 (q.2+n) i
  have hG : Measurable G := measurable_from_prod_countable_left fun t =>
    (measurable_pi_apply i).comp (measurable_pi_apply (t+n))
  exact (hG.comp (measurable_id.prodMk (measurable_regenerationPathTime N))).sub
    ((measurable_of_countable (fun d : ℕ => (d : ℤ))).comp
      SwarmChainRegen.measurable_firstRegenLevel)

private theorem regenerationPathBlock_eq_on_cell {N : ℕ} (p : ℝ) (m : ℕ)
    (hN : 0 < N) (q : LevelTime) {U : Array N}
    (hU : U ∈ rawFirstCell p m q univ) :
    regenerationPathBlock (posPath p m U) =
      (q.1.1,q.1.2,fun n => pastProj p m q.1.2 U
        ⟨min n q.1.2,Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
  have hD := firstLevel_eq_of_rawFirstCell p m q hN hU
  have hT := firstTime_eq_of_rawFirstCell p m q hN hU
  change SwarmChainRegen.firstRegenLevel (posPath p m U) = q.1.1 at hD
  change regenerationPathTime (posPath p m U) = q.1.2 at hT
  unfold regenerationPathBlock
  rw [hD,hT]
  rfl

-- The one-block factorisation on the law of the paths themselves.
theorem regeneration_path_factor (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (A : Set (ℕ × ℕ × RegenPath.Path N)) (hA : MeasurableSet A)
    (B : Set (RegenPath.Path N)) (hB : MeasurableSet B) :
    let ν := (SwarmFB.seedCond (p := p) (m := m) (N := N)).map (posPath p m)
    ν (regenerationPathBlock ⁻¹' A ∩ regenerationPathFuture ⁻¹' B) =
      ν (regenerationPathBlock ⁻¹' A) * ν B := by
  dsimp only
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let X := posPath (N := N) p m
  let ν := μ.map X
  let F := regenerationPathBlock (N := N)
  let R := regenerationPathFuture (N := N)
  let C (q : LevelTime) : Set (Fin (q.1.2+1) → Fin N → ℤ) :=
    {Y | (q.1.1,q.1.2,fun n => Y
      ⟨min n q.1.2,Nat.lt_succ_of_le (min_le_right _ _)⟩) ∈ A}
  have hC (q : LevelTime) : MeasurableSet (C q) := by
    have hY : Measurable (fun Y : Fin (q.1.2+1) → Fin N → ℤ =>
        fun n : ℕ => Y ⟨min n q.1.2,Nat.lt_succ_of_le (min_le_right _ _)⟩) :=
      measurable_pi_lambda _ (fun n => measurable_pi_apply _)
    exact (measurable_const.prodMk (measurable_const.prodMk hY)) hA
  let H := ⋃ q : LevelTime, rawFirstCell p m q univ ∩
    {U | pastProj p m q.1.2 U ∈ C q}
  have hN₀ : 0 < N := by omega
  have hfinite : ∀ᵐ U ∂μ, RegenPath.D (X U) ≠ ⊤ := by
    have hnull : arrayMeasure N {U | RegenPath.D (X U) = ⊤} = 0 := by
      have h := ae_first_regeneration_finite (N := N) hp₀ hp₁ hm hN
      simpa only [ae_iff, not_ne_iff] using h
    rw [ae_iff]
    simp only [not_ne_iff]
    change μ {U | RegenPath.D (X U) = ⊤} = 0
    rw [SwarmFB.seedCond_apply SwarmFB.measurableSet_seedSet]
    have hz : arrayMeasure N (SwarmFB.seedSet (p := p) (m := m) (N := N) ∩
        {U | RegenPath.D (X U) = ⊤}) = 0 :=
      measure_mono_null Set.inter_subset_right hnull
    rw [hz,mul_zero]
  have hH : ∀ᵐ U ∂μ, (U ∈ H) = (F (X U) ∈ A) := by
    filter_upwards [hfinite] with U hU
    apply propext
    constructor
    · intro h
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp h
      change regenerationPathBlock (posPath p m U) ∈ A
      rw [regenerationPathBlock_eq_on_cell p m hN₀ q hq.1]
      exact hq.2
    · intro h
      have hx : U ∈ ⋃ q : LevelTime, rawFirstCell p m q univ := by
        rw [iUnion_rawFirstCell_univ p m hN₀]
        exact hU
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨q,hq,?_⟩
      change regenerationPathBlock (posPath p m U) ∈ A at h
      rw [regenerationPathBlock_eq_on_cell p m hN₀ q hq] at h
      exact h
  have hR (U : Array N) : R (X U) = firstFutureZ p m U := by
    rfl
  have hfactor := seed_regeneration_independence N m p hN hm hp₀ hp₁ C hC B hB
  change μ (H ∩ {U | firstFutureZ p m U ∈ B}) = μ H * ν B at hfactor
  change ν (F ⁻¹' A ∩ R ⁻¹' B) = ν (F ⁻¹' A) * ν B
  rw [Measure.map_apply (measurable_posPath p m N)
    (((measurable_regenerationPathBlock N) hA).inter ((measurable_regenerationPathFuture N) hB)),
    Measure.map_apply (measurable_posPath p m N) ((measurable_regenerationPathBlock N) hA)]
  have he₁ : μ (X ⁻¹' (F ⁻¹' A ∩ R ⁻¹' B)) =
      μ (H ∩ {U | firstFutureZ p m U ∈ B}) := by
    apply measure_congr
    filter_upwards [hH] with U hU
    change (F (X U) ∈ A ∧ R (X U) ∈ B) = (U ∈ H ∧ firstFutureZ p m U ∈ B)
    rw [hU,hR]
  have he₂ : μ (X ⁻¹' (F ⁻¹' A)) = μ H := by
    apply measure_congr
    exact hH.mono fun U hU => hU.symm
  rw [he₁,he₂,hfactor]

-- Successive actual finite regeneration paths are IID under P*.
theorem actual_regeneration_paths_iid (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let ν := (SwarmFB.seedCond (p := p) (m := m) (N := N)).map (posPath p m)
    iIndepFun (successiveBlock (regenerationPathBlock (N := N)) regenerationPathFuture) ν ∧
      ∀ n, ν.map (successiveBlock regenerationPathBlock regenerationPathFuture n) =
        ν.map regenerationPathBlock := by
  dsimp only
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let _ : IsProbabilityMeasure μ := SwarmFB.seedCond_isProbabilityMeasure
    (SwarmSeed.strictPos_measure_ne_zero hp₀ hp₁ hm hN)
  let ν := μ.map (posPath p m)
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (measurable_posPath p m N).aemeasurable
  exact successive_blocks_iid (μ := ν) regenerationPathBlock regenerationPathFuture
    (measurable_regenerationPathBlock N) (measurable_regenerationPathFuture N)
    (fun A B hA hB => regeneration_path_factor N m p hN hm hp₀ hp₁ A hA B hB)

end ActualRegenerationPaths


section ExactRecordStatements

-- A single measurable function of a finite translated record interval.
-- On paths where either record time is infinite the observation is set to zero.
noncomputable def finiteRecordReward {N : ℕ}
    (g : ℕ × RegenPath.Path N → ℝ) (r : ℕ) (X : RegenPath.Path N) : ℝ :=
  if recordTime X r = ⊤ ∨ recordTime X (r+1) = ⊤ then 0 else
    g ((recordDuration X r).toNat,
      fun n i => X ((recordTime X r).toNat + min n (recordDuration X r).toNat) i - (r : ℤ))

private theorem measurable_finiteRecordReward {N : ℕ}
    (g : ℕ × RegenPath.Path N → ℝ) (hg : Measurable g) (r : ℕ) :
    Measurable (finiteRecordReward g r) := by
  have hs := (measurable_of_countable (fun x : ℕ∞ => x.toNat)).comp
    (measurable_recordTime (N := N) r)
  have hw := (measurable_of_countable (fun x : ℕ∞ => x.toNat)).comp
    (measurable_recordDuration (N := N) r)
  have hP : Measurable (fun X : RegenPath.Path N => fun n i =>
      X ((recordTime X r).toNat + min n (recordDuration X r).toNat) i - (r : ℤ)) := by
    refine measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun i => ?_
    let G : RegenPath.Path N × (ℕ × ℕ) → ℤ :=
      fun q => q.1 (q.2.1 + min n q.2.2) i
    have hG : Measurable G := measurable_from_prod_countable_left fun k =>
      (measurable_pi_apply i).comp (measurable_pi_apply (k.1 + min n k.2))
    exact (hG.comp (measurable_id.prodMk (hs.prodMk hw))).sub_const (r : ℤ)
  have hbad : MeasurableSet {X : RegenPath.Path N |
      recordTime X r = ⊤ ∨ recordTime X (r+1) = ⊤} :=
    ((measurable_recordTime r) (measurableSet_singleton ⊤)).union
      ((measurable_recordTime (r+1)) (measurableSet_singleton ⊤))
  exact measurable_const.piecewise hbad (hg.comp (hw.prodMk hP))

private theorem finiteRecordReward_shift {N : ℕ} (g : ℕ × RegenPath.Path N → ℝ)
    {X : RegenPath.Path N} {t d : ℕ} (hrec : SwarmChain.pathRec t (d : ℤ) X)
    (r : ℕ) :
    finiteRecordReward g r (SwarmChain.pathRel t (d : ℤ) X) =
      finiteRecordReward g (d+r) X := by
  let Y := SwarmChain.pathRel t (d : ℤ) X
  have hs := recordTime_add_eq_of_pathRec hrec r
  have ht := recordTime_add_eq_of_pathRec hrec (r+1)
  have hw := recordDuration_pathRel hrec r
  have hnext : d+r+1 = d+(r+1) := by omega
  change recordTime X (d+r) = (t : ℕ∞) + recordTime Y r at hs
  change recordTime X (d+(r+1)) = (t : ℕ∞) + recordTime Y (r+1) at ht
  change recordDuration Y r = recordDuration X (d+r) at hw
  change finiteRecordReward g r Y = _
  unfold finiteRecordReward
  rw [hnext,hs,ht,hw]
  simp only [ENat.add_eq_top, ENat.natCast_ne_top, false_or]
  split_ifs with h
  · rfl
  · have hfin : recordTime Y r ≠ ⊤ := fun htop => h (Or.inl htop)
    rw [ENat.toNat_add (ENat.natCast_ne_top t) hfin, ENat.toNat_natCast]
    congr 1
    apply Prod.ext
    · rfl
    · funext n i
      change X (t + ((recordTime Y r).toNat +
        min n (recordDuration X (d+r)).toNat)) i - (d : ℤ) - (r : ℤ) =
        X (t + (recordTime Y r).toNat + min n (recordDuration X (d+r)).toNat) i -
          ((d+r : ℕ) : ℤ)
      rw [Nat.add_assoc, Nat.cast_add]
      ring

-- Exact finite-path observation version of Lemma record-average.
theorem finite_record_reward_cesaro (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1)
    (g : ℕ × RegenPath.Path N → ℝ) (hg : Measurable g)
    (h₀ : ∀ z, 0 ≤ g z) (h₁ : ∀ z, g z ≤ 1) :
    let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
    let D := firstLevel (N := N) p m
    let F := fun U => ∑ r ∈ Finset.range (D U), finiteRecordReward g r (posPath p m U)
    let v := fun r => ∫ U, finiteRecordReward g r (posPath p m U) ∂arrayMeasure N
    let a := (∫ U, F U ∂μ) / (∫ U, (D U : ℝ) ∂μ)
    Integrable F μ ∧
      Tendsto (fun R : ℕ => (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, v r)
        atTop (nhds a) ∧ a ≤ limsup v atTop := by
  apply record_reward_cesaro N m p hN hm hp₀ hp₁ (finiteRecordReward g)
    (measurable_finiteRecordReward g hg)
  · intro r X
    unfold finiteRecordReward
    split_ifs
    · exact le_rfl
    · exact h₀ _
  · intro r X
    unfold finiteRecordReward
    split_ifs
    · norm_num
    · exact h₁ _
  · intro X t d hrec r
    exact finiteRecordReward_shift g hrec r

-- Measurability at a fixed time, separated from the random finite sum.
private theorem measurable_diameter_indicator (N m : ℕ) [Nonempty (Fin N)]
    (p x : ℝ) (t : ℕ) :
    Measurable (fun U : Array N => if x ≤ pathDiameter t (posPath p m U)
      then (1 : ℝ) else 0) := by
  have h : MeasurableSet {U : Array N | x ≤ pathDiameter t (posPath p m U)} :=
    ((measurable_pathDiameter t).comp (measurable_posPath p m N)) measurableSet_Ici
  exact measurable_const.piecewise h measurable_const

-- Abstract the domain before composing with the random summation limit.
private theorem measurable_random_sum {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → ℕ) (f : ℕ → Ω → ℝ) (hT : Measurable T)
    (hf : ∀ t, Measurable (f t)) :
    Measurable (fun U => ∑ t ∈ Finset.range (T U), f t U) := by
  let G : Ω × ℕ → ℝ := fun q => ∑ t ∈ Finset.range q.2, f t q.1
  have hG : Measurable G := measurable_from_prod_countable_left fun k =>
    Finset.measurable_sum (Finset.range k) (fun t _ => hf t)
  have hpair : Measurable (fun U : Ω => (U,T U)) := measurable_id.prodMk hT
  exact hG.comp hpair

-- Proposition max-occupation in ordinary expectations, with integrability.
set_option maxHeartbeats 2000000 in
theorem regeneration_occupation_integrable (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
    let β : ℕ := if N = 2 then 2 else if m < N then 1 else 3
    let F := fun (x : ℝ) (U : Array N) =>
      ∑ t ∈ Finset.range (firstTime p m U),
        (if x ≤ pathDiameter t (posPath p m U) then (1 : ℝ) else 0)
    (∀ x, Integrable (F x) μ) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
        (∫ U, F x U ∂μ) ≤ Real.exp (-c * x ^ (1 / (β : ℝ))) := by
  dsimp only
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let T := firstTime (N := N) p m
  let F (x : ℝ) (U : Array N) :=
    ∑ t ∈ Finset.range (T U), (if x ≤ pathDiameter t (posPath p m U) then (1 : ℝ) else 0)
  have hT : Measurable T := measurable_firstTime p m
  have hmeas (x : ℝ) : Measurable (F x) := by
    exact measurable_random_sum T
      (fun t U => if x ≤ pathDiameter t (posPath p m U) then (1 : ℝ) else 0)
      hT (measurable_diameter_indicator N m p x)
  have hnon (x : ℝ) (U : Array N) : 0 ≤ F x U := by
    apply Finset.sum_nonneg
    intro t ht
    split_ifs <;> norm_num
  have hiT : Integrable (fun U => (T U : ℝ)) μ :=
    (regeneration_basic N m p hN hm hp₀ hp₁).2.2.2.2.1
  have hi (x : ℝ) : Integrable (F x) μ := by
    apply hiT.mono' (hmeas x).aestronglyMeasurable
    filter_upwards with U
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon x U)]
    calc
      F x U ≤ ∑ t ∈ Finset.range (T U), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        split_ifs <;> norm_num
      _ = (T U : ℝ) := by simp
  refine ⟨hi,?_⟩
  obtain ⟨c,hc,h⟩ := regeneration_occupation_expectation N m p hN hm hp₀ hp₁
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with x hx
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnon x))
    (hmeas x).aestronglyMeasurable]
  refine le_trans ?_ hx
  apply le_of_eq
  congr 1
  apply lintegral_congr
  intro U
  rw [show ENNReal.ofReal (F x U) =
      ∑ t ∈ Finset.range (T U), ENNReal.ofReal
        (if x ≤ pathDiameter t (posPath p m U) then (1 : ℝ) else 0) by
    apply ENNReal.ofReal_sum_of_nonneg
    intro t ht
    split_ifs <;> norm_num]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : x ≤ pathDiameter t (posPath p m U)
  · simp [h, Set.indicator_of_mem]
  · simp [h, Set.indicator_of_notMem]

-- The square-duration sum is integrable in the ordinary real-valued sense.
theorem record_duration_second_moment_integrable (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hN : 2 ≤ N) (hm : 2 ≤ m) (hp₀ : 1 / 2 < p) (hp₁ : p < 1) :
    Integrable (fun U : Array N =>
      ∑ r ∈ Finset.range (firstLevel p m U),
        (((recordDuration (posPath p m U) r).toNat ^ 2 : ℕ) : ℝ))
      (SwarmFB.seedCond (p := p) (m := m) (N := N)) := by
  let μ := SwarmFB.seedCond (p := p) (m := m) (N := N)
  let D := firstLevel (N := N) p m
  let f (r : ℕ) (U : Array N) : ℝ :=
    (((recordDuration (posPath p m U) r).toNat ^ 2 : ℕ) : ℝ)
  let F (U : Array N) := ∑ r ∈ Finset.range (D U), f r U
  change Integrable F μ
  have hf (r : ℕ) : Measurable (f r) :=
    (measurable_of_countable (fun e : ℕ∞ => ((e.toNat ^ 2 : ℕ) : ℝ))).comp
      ((measurable_recordDuration r).comp (measurable_posPath p m N))
  have hF : Measurable F :=
    measurable_random_sum D f (measurable_firstLevel (N := N) p m) hf
  have hnon (r : ℕ) (U : Array N) : 0 ≤ f r U := by
    dsimp [f]
    positivity
  have hFnon (U : Array N) : 0 ≤ F U :=
    Finset.sum_nonneg (fun r _ => hnon r U)
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hFnon)]
  have hEq (U : Array N) : ENNReal.ofReal (F U) =
      ∑ r ∈ Finset.range (D U),
        (((recordDuration (posPath p m U) r).toNat ^ 2 : ℕ) : ℝ≥0∞) := by
    change ENNReal.ofReal (∑ r ∈ Finset.range (D U), f r U) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => hnon r U)]
    apply Finset.sum_congr rfl
    intro r hr
    exact ENNReal.ofReal_natCast _
  rw [lintegral_congr hEq]
  exact lt_top_iff_ne_top.mpr (record_duration_second_moment N m p hN hm hp₀ hp₁)

end ExactRecordStatements

section StoppedConditionalProbability

open Swarming.Enl

-- An integral inequality on all events in a sub-sigma algebra is
-- equivalent to the corresponding order of conditional expectations.
private theorem condExp_le_of_tests {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : @Measure Ω m₀) [IsFiniteMeasure μ]
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ A : Set Ω, MeasurableSet[m] A →
      (∫ U in A, f U ∂μ) ≤ ∫ U in A, g U ∂μ) :
    μ[f | m] ≤ᵐ[μ] μ[g | m] := by
  have hf' : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have hg' : StronglyMeasurable[m] (μ[g | m]) := stronglyMeasurable_condExp
  have hfi : Integrable (μ[f | m]) μ := integrable_condExp
  have hgi : Integrable (μ[g | m]) μ := integrable_condExp
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setIntegral_le (hfi.trim hm hf') (hgi.trim hm hg')
  intro A hA _
  rw [← setIntegral_trim hm hf' hA, ← setIntegral_trim hm hg' hA,
    setIntegral_condExp hm hf hA, setIntegral_condExp hm hg hA]
  exact h A hA

-- The record trial lower bound in the sigma algebra at the group record time.
theorem record_trial_conditional (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (A : Finset (Fin N)) (hA : A.Nonempty)
    (y : ℤ) (hy : 0 ≤ y) :
    let hS := isStoppingTime_sigmaA p m A hA y
    ∀ᵐ U ∂arrayMeasure N,
      (1-p)^((2*m-1)*A.card) ≤
        (arrayMeasure N)[(GammaSet p m hA y).indicator (fun _ => (1 : ℝ)) |
          hS.measurableSpace] U := by
  dsimp only
  let hS := isStoppingTime_sigmaA p m A hA y
  let μ := arrayMeasure N
  let G := GammaSet p m hA y
  let c : ℝ := (1-p)^((2*m-1)*A.card)
  let f : Array N → ℝ := fun _ => c
  let g : Array N → ℝ := G.indicator (fun _ => 1)
  have hG : MeasurableSet G := measurableSet_GammaSet m A hA y
  have hfi : Integrable f μ := integrable_const _
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).indicator hG
  have hc : 0 ≤ 1-p := by linarith
  have h := condExp_le_of_tests hS.measurableSpace_le μ f g hfi hgi (by
    intro H hH
    have hs (n : ℕ) : MeasurableSet[enlFilt p m n]
        (H ∩ {U : Array N | sigmaA p m U hA y = (n : WithTop ℕ)}) :=
      (hS.measurableSet_inter_eq_iff H n).mp
        (hH.inter (hS.measurableSet_eq_of_countable' n))
    have hb := record_trial_stopped N m p hp₀ hp₁ A hA y hy H hs
    have hr := ENNReal.toReal_mono (measure_ne_top μ _) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc] at hr
    change (∫ U in H, c ∂μ) ≤ ∫ U in H, G.indicator (fun _ => (1 : ℝ)) U ∂μ
    rw [setIntegral_const, smul_eq_mul, setIntegral_indicator hG,
      setIntegral_one_eq_measureReal]
    simpa only [c, μ, Measure.real_def, mul_comm] using hr)
  change μ[f | hS.measurableSpace] ≤ᵐ[μ] μ[g | hS.measurableSpace] at h
  have he : μ[f | hS.measurableSpace] = f :=
    condExp_const hS.measurableSpace_le c
  rw [he] at h
  exact h

-- Measurability of a countable choice of measurable functions.
private theorem measurable_nat_index {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (S : Ω → ℕ) (hS : Measurable S)
    (f : ℕ → Ω → E) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun U => f (S U) U) := by
  let F : Ω × ℕ → E := fun q => f q.2 q.1
  have hF : Measurable F := measurable_from_prod_countable_left fun n => hf n
  exact hF.comp (measurable_id.prodMk hS)

private theorem nat_stopping_slice_eq {Ω : Type*} (S : Ω → ℕ) (n : ℕ) :
    {U : Ω | S U = n} = {U : Ω | (S U : WithTop ℕ) = (n : WithTop ℕ)} := by
  ext U
  change S U = n ↔ (S U : WithTop ℕ) = (n : WithTop ℕ)
  exact ⟨fun e => congrArg (fun k : ℕ => (k : WithTop ℕ)) e,
    fun e => WithTop.coe_injective e⟩

-- The large-diameter trial in conditional probability form, on the
-- stopped event where the initial time is a record.
theorem max_trial_conditional (N m : ℕ) [Nonempty (Fin N)] (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (hm : 2 ≤ m) (hN : 2 ≤ N) :
    let β : ℕ := if N = 2 then 2 else if m < N then 1 else 3
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ C * (L : ℝ)^3 ∧
      ∀ (S : Array N → ℕ)
        (hS : IsStoppingTime (enlFilt (N := N) p m)
          (fun U => (S U : WithTop ℕ))) (G : Set (Array N)),
        MeasurableSet[hS.measurableSpace] G →
        (∀ U ∈ G, ∃ r : ℤ, RecordAt p m U (S U) r) →
        ∀ᵐ U ∂arrayMeasure N, U ∈ G →
          Real.exp (-C * (L : ℝ)) ≤
          (arrayMeasure N)[{V | ∃ u ≤ d,
            a * (L : ℝ)^β ≤ pathDiameter (S V + u) (posPath p m V)}.indicator
            (fun _ => (1 : ℝ)) | hS.measurableSpace] U := by
  dsimp only
  obtain ⟨a,C,ha,hC,h⟩ := max_trial_stopped N m p hp₀ hp₁ hm hN
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [h] with L hL
  obtain ⟨d,hd,hd',htrial⟩ := hL
  refine ⟨d,hd,hd',?_⟩
  intro S hS G hG hrec
  let μ := arrayMeasure N
  let c := Real.exp (-C * (L : ℝ))
  let β : ℕ := if N = 2 then 2 else if m < N then 1 else 3
  let B : Set (Array N) := {V | ∃ u ≤ d,
    a * (L : ℝ)^β ≤ pathDiameter (S V + u) (posPath p m V)}
  have hslice (n : ℕ) : MeasurableSet[enlFilt p m n] {U : Array N | S U = n} := by
    rw [nat_stopping_slice_eq S n]
    exact hS.measurableSet_eq_of_countable n
  have hSm : Measurable S := by
    intro t ht
    have he : S ⁻¹' t = ⋃ n ∈ t, {U : Array N | S U = n} := by
      ext U
      simp
    rw [he]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (enlFilt (N := N) p m).le n _ (hslice n)
  have hmD (u : ℕ) : Measurable (fun V : Array N =>
      pathDiameter (S V + u) (posPath p m V)) := by
    exact measurable_nat_index S hSm
      (fun n V => pathDiameter (n+u) (posPath p m V))
      (fun n => (measurable_pathDiameter (n+u)).comp (measurable_posPath p m N))
  have hB : MeasurableSet B := by
    have he : B = ⋃ u : ℕ, ⋃ (_ : u ≤ d),
        {V : Array N | a * (L : ℝ)^β ≤ pathDiameter (S V + u) (posPath p m V)} := by
      ext V
      simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ =>
      (hmD u) measurableSet_Ici
  have hG₀ : MeasurableSet G := hS.measurableSpace_le _ hG
  let f : Array N → ℝ := G.indicator (fun _ => c)
  let g : Array N → ℝ := B.indicator (fun _ => 1)
  have hfi : Integrable f μ := (integrable_const c).indicator hG₀
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).indicator hB
  have hc := condExp_le_of_tests hS.measurableSpace_le μ f g hfi hgi (by
    intro H hH
    have hHG : MeasurableSet[hS.measurableSpace] (H ∩ G) := hH.inter hG
    have hs (n : ℕ) : MeasurableSet[enlMeas p m n]
        ((H ∩ G) ∩ {U : Array N | S U = n}) := by
      rw [nat_stopping_slice_eq S n]
      exact (hS.measurableSet_inter_eq_iff (H ∩ G) n).mp
        (hHG.inter (hS.measurableSet_eq_of_countable' n))
    have hb := htrial S (H ∩ G) hs (fun U hU => hrec U hU.2)
    have hb' : c * μ.real (H ∩ G) ≤ μ.real ((H ∩ G) ∩ B) := hb
    have hb'' := hb'.trans (measureReal_mono
      (show (H ∩ G) ∩ B ⊆ H ∩ B from fun U hU => ⟨hU.1.1,hU.2⟩)
      (measure_ne_top μ _))
    change (∫ U in H, G.indicator (fun _ => c) U ∂μ) ≤
      ∫ U in H, B.indicator (fun _ => (1 : ℝ)) U ∂μ
    rw [setIntegral_indicator hG₀, setIntegral_const, smul_eq_mul,
      setIntegral_indicator hB, setIntegral_one_eq_measureReal]
    simpa only [mul_comm] using hb'')
  have hfm : StronglyMeasurable[hS.measurableSpace] f :=
    (measurable_const.indicator hG).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable hS.measurableSpace_le hfm hfi] at hc
  filter_upwards [hc] with U hU hUG
  change f U ≤ μ[g | hS.measurableSpace] U at hU
  rw [show f U = c from Set.indicator_of_mem hUG _] at hU
  exact hU

open Swarming Swarming.Trajectory Swarming.StepCross SwarmSpeed
  SwarmSpeed.Frozen SwarmDischarge SwarmStop SwarmBad in
-- The crossing bound as a conditional probability at the stopping time.
-- The raw potential is measurable there on the specified starting event.
theorem crossing_conditional (N m : ℕ) (p : ℝ)
    (hp₀ : 1 / 2 < p) (hp₁ : p < 1) (i j : Fin N) (hij : i ≠ j)
    (b0 b1 : ℕ) (hb : b0 < b1) (S : Array N → ℕ)
    (hS : IsStoppingTime (enlFilt (N := N) p m)
      (fun U => (S U : WithTop ℕ))) (A : Set (Array N))
    (hA : MeasurableSet[hS.measurableSpace] A)
    (hsub : ∀ U ∈ A, badPos p m U i j (b1 : ℤ) (S U)) :
    ∀ᵐ U ∂arrayMeasure N, U ∈ A →
      (arrayMeasure N)[{V : Array N |
        ∃ n : ℕ, (trajectory p m V (S V+n)).pos i = (b0 : ℤ) ∧
          ∀ k < n, (trajectory p m V (S V+k)).pos i ≠ (b1 : ℤ)+1}.indicator
          (fun _ => (1 : ℝ)) | hS.measurableSpace] U ≤
        R (windowWeight p m j U) b0 b1 := by
  classical
  let μ := arrayMeasure N
  let E (s : ℕ) := {U : Array N | S U = s}
  let B : Set (Array N) := {V | ∃ n : ℕ,
    (trajectory p m V (S V+n)).pos i = (b0 : ℤ) ∧
    ∀ k < n, (trajectory p m V (S V+k)).pos i ≠ (b1 : ℤ)+1}
  let F (U : Array N) := R (windowWeight p m j U) b0 b1
  have hs (s : ℕ) : E s = {U : Array N |
      (S U : WithTop ℕ) = (s : WithTop ℕ)} := by
    exact nat_stopping_slice_eq S s
  have hs₀ (s : ℕ) : MeasurableSet[enlFilt p m s] (E s) := by
    rw [hs s]
    exact hS.measurableSet_eq_of_countable s
  have hs₁ (s : ℕ) : MeasurableSet[hS.measurableSpace] (E s) := by
    rw [hs s]
    exact hS.measurableSet_eq_of_countable' s
  have hSmeas : Measurable S := by
    intro t ht
    have he : S ⁻¹' t = ⋃ s ∈ t, E s := by
      ext U
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      (enlFilt (N := N) p m).le s _ (hs₀ s)
  have hpos (n : ℕ) : Measurable (fun V : Array N =>
      (trajectory p m V (S V+n)).pos i) := by
    change Measurable (fun V : Array N => posPath p m V (S V+n) i)
    apply measurable_nat_index S hSmeas
      (fun s V => (trajectory p m V (s+n)).pos i)
    intro s
    exact (enl_pos_measurable p m (s+n) le_rfl i).mono
      ((enlFilt (N := N) p m).le (s+n)) le_rfl
  have hB : MeasurableSet B := by
    have he : B = ⋃ n : ℕ,
        {V : Array N | (trajectory p m V (S V+n)).pos i = (b0 : ℤ)} ∩
        ⋂ k : ℕ, ⋂ (_ : k < n),
          {V : Array N | (trajectory p m V (S V+k)).pos i ≠ (b1 : ℤ)+1} := by
      ext V
      simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun (hpos n) measurable_const).inter
        (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          (measurableSet_eq_fun (hpos k) measurable_const).compl)
  have hA₀ : MeasurableSet A := hS.measurableSpace_le _ hA
  have hFi : Integrable F μ := by
    refine Integrable.of_bound (measurable_windowPotential p m j b0 b1).aestronglyMeasurable 1 ?_
    filter_upwards with U
    change ‖R (windowWeight p m j U) b0 b1‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (windowPotential_bounds hp₀.le hp₁ j b0 b1 U).1]
    exact (windowPotential_bounds hp₀.le hp₁ j b0 b1 U).2
  let f := A.indicator (B.indicator (fun _ : Array N => (1 : ℝ)))
  let g := A.indicator F
  have hfi : Integrable f μ := ((integrable_const (1 : ℝ)).indicator hB).indicator hA₀
  have hgi : Integrable g μ := hFi.indicator hA₀
  have hgm : Measurable[hS.measurableSpace] g := by
    intro t ht
    have he : g ⁻¹' t = ⋃ s : ℕ,
        (A.indicator (fun V : Array N => R (revealedWF p m j s V) b0 b1) ⁻¹' t) ∩ E s := by
      ext U
      constructor
      · intro hU
        apply Set.mem_iUnion.mpr
        refine ⟨S U,?_,rfl⟩
        by_cases hUA : U ∈ A
        · simpa only [g, Set.mem_preimage, Set.indicator_of_mem hUA,
            F, windowPotential_eq_revealed_nat hp₀.le m (S U) b0 b1 (hsub U hUA)] using hU
        · simpa only [g, Set.mem_preimage, Set.indicator_of_notMem hUA] using hU
      · intro hU
        obtain ⟨s,hsU,heU⟩ := Set.mem_iUnion.mp hU
        change S U = s at heU
        subst s
        by_cases hUA : U ∈ A
        · simpa only [g, Set.mem_preimage, Set.indicator_of_mem hUA, F,
            windowPotential_eq_revealed_nat hp₀.le m (S U) b0 b1 (hsub U hUA)] using hsU
        · simpa only [g, Set.mem_preimage, Set.indicator_of_notMem hUA] using hsU
    rw [he]
    apply MeasurableSet.iUnion
    intro s
    have hAs : MeasurableSet[enlFilt p m s] (A ∩ E s) := by
      rw [hs s]
      exact (hS.measurableSet_inter_eq_iff A s).mp
        (hA.inter (hS.measurableSet_eq_of_countable' s))
    have hR : Measurable[enlFilt p m s]
        (fun V : Array N => R (revealedWF p m j s V) b0 b1) :=
      measurable_R_diag (fun x => measurable_revealedWeight_enlFilt p m s j (x : ℤ)) b0 b1
    have hEq :
        (A.indicator (fun V : Array N => R (revealedWF p m j s V) b0 b1) ⁻¹' t) ∩ E s =
        ((A ∩ E s).indicator (fun V : Array N => R (revealedWF p m j s V) b0 b1) ⁻¹' t) ∩ E s := by
      ext U
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor <;> rintro ⟨hU,hsU⟩ <;> refine ⟨?_,hsU⟩ <;>
        by_cases hUA : U ∈ A <;>
        simp_all only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff,
          true_and, false_and, not_false_eq_true]
    rw [hEq]
    have htest : MeasurableSet[enlFilt p m s]
        (((A ∩ E s).indicator (fun V : Array N => R (revealedWF p m j s V) b0 b1) ⁻¹' t) ∩
          {U : Array N | (S U : WithTop ℕ) = (s : WithTop ℕ)}) :=
      (((hR.indicator hAs) ht).inter (hS.measurableSet_eq_of_countable s))
    have htest' := (hS.measurableSet_inter_eq_iff _ s).mpr htest
    have heq := congrArg (fun T : Set (Array N) =>
      ((A ∩ E s).indicator (fun V : Array N => R (revealedWF p m j s V) b0 b1) ⁻¹' t) ∩ T) (hs s)
    rw [heq]
    exact htest'
  have horder := condExp_le_of_tests hS.measurableSpace_le μ f g hfi hgi (by
    intro H hH
    have hHA : MeasurableSet[hS.measurableSpace] (H ∩ A) := hH.inter hA
    have ht (s : ℕ) : MeasurableSet[enlFilt p m s] ((H ∩ A) ∩ E s) := by
      rw [hs s]
      exact (hS.measurableSet_inter_eq_iff (H ∩ A) s).mp
        (hHA.inter (hS.measurableSet_eq_of_countable' s))
    have hb' := crossing_stopped N m p hp₀ hp₁ i j hij b0 b1 hb S
      (H ∩ A) ht (fun U hU => hsub U hU.2)
    change μ.real (B ∩ (H ∩ A)) ≤ ∫ U in H ∩ A, F U ∂μ at hb'
    change (∫ U in H, A.indicator (B.indicator (fun _ => (1 : ℝ))) U ∂μ) ≤
      ∫ U in H, A.indicator F U ∂μ
    rw [setIntegral_indicator hA₀, setIntegral_indicator hB,
      setIntegral_one_eq_measureReal, setIntegral_indicator hA₀]
    simpa only [Set.inter_comm B (H ∩ A)] using hb')
  rw [condExp_of_stronglyMeasurable hS.measurableSpace_le hgm.stronglyMeasurable hgi] at horder
  have hi := condExp_indicator (μ := μ) (m := hS.measurableSpace)
    ((integrable_const (1 : ℝ)).indicator hB) hA
  filter_upwards [horder,hi] with U hU hIU hUA
  change μ[f | hS.measurableSpace] U ≤ g U at hU
  change μ[f | hS.measurableSpace] U =
    A.indicator (μ[B.indicator (fun _ => (1 : ℝ)) | hS.measurableSpace]) U at hIU
  rw [hIU, Set.indicator_of_mem hUA] at hU
  simpa only [g, Set.indicator_of_mem hUA] using hU

-- Conditional maximal deviation bound for a bounded-increment martingale
-- at a finite stopping time.
theorem stopped_martingale_conditional {Ω : Type*} [M : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ M)
    (Q : ℕ → Ω → ℝ) (σ : Ω → ℕ)
    (hσ : IsStoppingTime ℱ (fun U => (σ U : WithTop ℕ)))
    (hQm : ∀ t, StronglyMeasurable[ℱ t] (Q t))
    (hQi : ∀ t, Integrable (Q t) μ)
    (hQ0 : ∀ t, μ[StoppedWindow.increments Q t | ℱ t] =ᵐ[μ] 0)
    (C : ℝ) (hC : 0 < C) (hbdd : ∀ t U, |Q (t+1) U - Q t U| ≤ C)
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ U ∂μ,
      μ[(StoppedWindow.stoppedWindow Q σ n ε).indicator (fun _ => (1 : ℝ)) |
        hσ.measurableSpace] U ≤
        2 * ((n : ℝ)+1)^2 * Real.exp (-(ε^2)/(4*(n : ℝ)*C^2)) := by
  classical
  let E := StoppedWindow.stoppedWindow Q σ n ε
  let c : ℝ := 2 * ((n : ℝ)+1) * Real.exp (-(ε^2)/(4*(n : ℝ)*C^2))
  let K : ℝ := 2 * ((n : ℝ)+1)^2 * Real.exp (-(ε^2)/(4*(n : ℝ)*C^2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hslice (j : ℕ) : MeasurableSet[ℱ j] {U : Ω | σ U = j} := by
    rw [nat_stopping_slice_eq σ j]
    exact hσ.measurableSet_eq_of_countable j
  have hSm : Measurable σ := by
    intro t ht
    have he : σ ⁻¹' t = ⋃ j ∈ t, {U : Ω | σ U = j} := by
      ext U
      simp
    rw [he]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      ℱ.le j _ (hslice j)
  have hq (k : ℕ) : Measurable (fun U => Q (σ U+k) U) :=
    measurable_nat_index σ hSm (fun j => Q (j+k))
      (fun j => (hQm (j+k)).measurable.mono (ℱ.le _) le_rfl)
  have hE : MeasurableSet E := by
    have he : E = ⋃ s : ℕ, ⋃ (_ : s ≤ n), ⋃ k : ℕ, ⋃ (_ : k ≤ n-s),
        {U : Ω | ε ≤ |Q (σ U+s+k) U - Q (σ U+s) U|} := by
      ext U
      simp [E, StoppedWindow.stoppedWindow]
    rw [he]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
        by
          have hm : Measurable (fun U => Q (σ U+s+k) U) := by
            simpa only [Nat.add_assoc] using hq (s+k)
          exact measurableSet_le measurable_const ((hm.sub (hq s)).abs)
  let f : Ω → ℝ := E.indicator (fun _ => 1)
  let g : Ω → ℝ := fun _ => K
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).indicator hE
  have hgi : Integrable g μ := integrable_const _
  have htest (H : Set Ω) (hH : MeasurableSet[hσ.measurableSpace] H) :
      μ.real (H ∩ E) ≤ K * μ.real H := by
    let B (j : ℕ) := H ∩ {U : Ω | σ U = j}
    have hB (j : ℕ) : MeasurableSet[ℱ j] (B j) := by
      dsimp [B]
      rw [nat_stopping_slice_eq σ j]
      exact (hσ.measurableSet_inter_eq_iff H j).mp
        (hH.inter (hσ.measurableSet_eq_of_countable' j))
    have hdisj : Pairwise (Function.onFun Disjoint B) := by
      intro j k hjk
      exact Set.disjoint_left.mpr fun U hj hk => hjk (hj.2.symm.trans hk.2)
    have hunion : (⋃ j, B j) = H := by
      ext U
      simp [B]
    have hstep (s : ℕ) : μ.real (⋃ j, StoppedWindow.bandWindow Q B n ε s j)
        ≤ c * μ.real H := by
      have hsum : (∑' j, μ (StoppedWindow.bandWindow Q B n ε s j)) ≤
          ENNReal.ofReal c * μ H := by
        calc
          _ ≤ ∑' j, ENNReal.ofReal c * μ (B j) := by
            apply ENNReal.tsum_le_tsum
            intro j
            have hj := StoppedWindow.bandWindow_bound hQm hQi hQ0 hC hbdd hB hn hε s j
            have hj' : μ.real (StoppedWindow.bandWindow Q B n ε s j) ≤
                c * μ.real (B j) := by
              simpa only [c, mul_comm] using hj
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (StoppedWindow.bandWindow Q B n ε s j))]
            refine (ENNReal.ofReal_le_ofReal hj').trans_eq ?_
            rw [ENNReal.ofReal_mul hc, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
          _ = _ := by
            rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj (fun j => ℱ.le j _ (hB j)), hunion]
      have hfin : ENNReal.ofReal c * μ H ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ H)
      have hmass := (measure_iUnion_le (fun j => StoppedWindow.bandWindow Q B n ε s j)).trans hsum
      have hr := ENNReal.toReal_mono hfin hmass
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hr
    have hsub : H ∩ E ⊆
        ⋃ s ∈ Finset.range (n+1), ⋃ j, StoppedWindow.bandWindow Q B n ε s j := by
      rintro U ⟨hUH,s,hs,k,hk,hdev⟩
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) ?_
      exact Set.mem_iUnion.mpr ⟨σ U, ⟨hUH,rfl⟩, k, hk.trans (Nat.sub_le n s), hdev⟩
    calc
      μ.real (H ∩ E) ≤ μ.real (⋃ s ∈ Finset.range (n+1),
          ⋃ j, StoppedWindow.bandWindow Q B n ε s j) :=
        measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ s ∈ Finset.range (n+1),
          μ.real (⋃ j, StoppedWindow.bandWindow Q B n ε s j) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Finset.range (n+1), c * μ.real H :=
        Finset.sum_le_sum fun s _ => hstep s
      _ = K * μ.real H := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        dsimp [c,K]
        ring
  have h := condExp_le_of_tests hσ.measurableSpace_le μ f g hfi hgi (by
    intro H hH
    change (∫ U in H, E.indicator (fun _ => (1 : ℝ)) U ∂μ) ≤ ∫ U in H, K ∂μ
    rw [setIntegral_indicator hE, setIntegral_one_eq_measureReal, setIntegral_const, smul_eq_mul]
    simpa only [mul_comm] using htest H hH)
  rw [condExp_const hσ.measurableSpace_le K] at h
  exact h

end StoppedConditionalProbability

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

#print axioms ManuscriptStatements.transience
#print axioms ManuscriptStatements.record_interval_tails

#print axioms ManuscriptStatements.spatial_moments
#print axioms ManuscriptStatements.record_trial_slice

#print axioms ManuscriptStatements.record_diameter_probability_le_interval
#print axioms ManuscriptStatements.record_tightness
#print axioms ManuscriptStatements.regeneration_occupation

#print axioms ManuscriptStatements.record_trial_concentration

#print axioms ManuscriptStatements.regeneration_occupation_expectation
#print axioms ManuscriptStatements.extremal_coalescence_max

#print axioms ManuscriptStatements.extremal_coalescence_min

#print axioms ManuscriptStatements.record_trial_stopped

#print axioms ManuscriptStatements.regeneration_basic

#print axioms ManuscriptStatements.crossing_at_time

#print axioms ManuscriptStatements.crossing_stopped

#print axioms ManuscriptStatements.spatial_averages

#print axioms ManuscriptStatements.max_trial_stopped

#print axioms ManuscriptStatements.stopped_weighted_jump_failure_le_exp
#print axioms ManuscriptStatements.stopped_minimum_occupation_failure_le_exp

#print axioms ManuscriptStatements.group_measure_right_piece
#print axioms ManuscriptStatements.group_condExp_inc

#print axioms ManuscriptStatements.group_condExp_martIncr
#print axioms ManuscriptStatements.group_stopped_weighted_jump_failure_le_exp
#print axioms ManuscriptStatements.outside_minimum_occupation_failure_le_exp

#print axioms ManuscriptStatements.outside_minimum_occupation_all_scales

#print axioms ManuscriptStatements.record_duration_second_moment

#print axioms ManuscriptStatements.first_regeneration_past_factor
#print axioms ManuscriptStatements.first_regeneration_independence

#print axioms ManuscriptStatements.separated_group_gap
#print axioms ManuscriptStatements.group_potential_comparison
#print axioms ManuscriptStatements.separated_group_position_drift

#print axioms ManuscriptStatements.separated_group_enlarged_strict
#print axioms ManuscriptStatements.separated_group_enlarged_drift

#print axioms ManuscriptStatements.occupation_comparison

#print axioms ManuscriptStatements.hstar_truncation
#print axioms ManuscriptStatements.spatial_bilateral_exponential_moment

#print axioms ManuscriptStatements.record_reward_average

#print axioms ManuscriptStatements.seed_regeneration_past_factor
#print axioms ManuscriptStatements.seed_regeneration_independence

#print axioms ManuscriptStatements.successive_blocks_iid

#print axioms ManuscriptStatements.regeneration_path_factor
#print axioms ManuscriptStatements.actual_regeneration_paths_iid

#print axioms ManuscriptStatements.record_reward_cesaro

#print axioms ManuscriptStatements.finite_record_reward_cesaro
#print axioms ManuscriptStatements.regeneration_occupation_integrable

#print axioms ManuscriptStatements.spatial_uniform_exponential_moments

#print axioms ManuscriptStatements.record_duration_second_moment_integrable

#print axioms ManuscriptStatements.spatial_uniform_real_exponential_moments
#print axioms ManuscriptStatements.hstar_series_convergence

#print axioms ManuscriptStatements.record_trial_conditional

#print axioms ManuscriptStatements.max_trial_conditional

#print axioms ManuscriptStatements.crossing_conditional

#print axioms ManuscriptStatements.stopped_martingale_conditional

#print axioms ManuscriptStatements.occupation_projected_weights
#print axioms ManuscriptStatements.occupation_projected_potential
#print axioms ManuscriptStatements.occupation_correction_bounds
#print axioms ManuscriptStatements.occupation_conditional_drift
#print axioms ManuscriptStatements.occupation_martingale
#print axioms ManuscriptStatements.occupation_martingale_moments
#print axioms ManuscriptStatements.occupation_martingale_limit
#print axioms ManuscriptStatements.occupation_correction_sum
#print axioms ManuscriptStatements.occupation_uniform_bound
