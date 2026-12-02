import EulerLean.Vortex.GlobalOutgoing
import EulerLean.Vortex.OutgoingDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Time growth and asymptotics of the actual outgoing neutral pairs

Source: Proposition 2.2, equations (2.9), (2.10), and (2.14), PDF page 15.
The section parameter K is fixed, R(0)=8K², and the common rotation of the
actual isolated trajectory is never adjusted. The time estimates below are
derived from its ODE and initial branch data.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace EulerLean.Vortex.OutgoingAsymptotics

open Intrinsic

def vector (u : ℝ → VortexState) (t : ℝ) : Plane := Outgoing.pairVector (u t).1 (u t).2
def midpoint (u : ℝ → VortexState) (t : ℝ) : Plane := Outgoing.pairMidpoint (u t).1 (u t).2
def vectorVelocity (u : ℝ → VortexState) (t : ℝ) : Plane :=
  positiveVelocity (u t).1 (u t).2 - negativeVelocity (u t).1 (u t).2
def midpointVelocity (u : ℝ → VortexState) (t : ℝ) : Plane :=
  (positiveVelocity (u t).1 (u t).2 + negativeVelocity (u t).1 (u t).2) / 2

/-- The first convergent improper integral in source (2.9). -/
def vectorLimit (u : ℝ → VortexState) : Plane :=
  vector u 0 + ∫ t in Ioi 0, vectorVelocity u t

def outDirection (u : ℝ → VortexState) : Plane := -kernel (vectorLimit u)

/-- The second convergent improper integral in source (2.9). -/
def midpointLimit (u : ℝ → VortexState) : Plane :=
  midpoint u 0 + ∫ t in Ioi 0, midpointVelocity u t - outDirection u

/-- Uniform linear square-root growth after the fixed section, with explicit
constants independent of K and of the particular orbit. -/
theorem radius_time_growth {r : ℝ → ℝ} {K : ℝ} (hK : 16 ≤ K)
    (hode : ∀ t ∈ Ici 0, HasDerivAt r (Outgoing.g (r t)) t)
    (hr : ∀ t ∈ Ici 0, 1 < r t) (hr₀ : r 0 = 8 * K ^ 2) :
    ∀ t ∈ Ici 0, (K + t) / 2 ≤ Real.sqrt (r t) ∧
      Real.sqrt (r t) ≤ 3 * (K + t) ∧ 16 ≤ r t := by
  have hKpos : 0 < K := by linarith
  have hzero : (0 : ℝ) ∈ Ici 0 := by simp
  have hmono := (GlobalOutgoing.radius_strictMonoOn hode hr).monotoneOn
  have hinit : 16 ≤ r 0 := by rw [hr₀]; nlinarith
  have hs₀ := Real.sqrt_nonneg (r 0)
  have hs₀sq := Real.sq_sqrt (by linarith : 0 ≤ r 0)
  have hs₀lo : K ≤ Real.sqrt (r 0) := by nlinarith
  have hs₀hi : Real.sqrt (r 0) ≤ 3 * K := by nlinarith
  intro t ht
  have hrt : 16 ≤ r t := hinit.trans (hmono hzero ht ht)
  have hgrowth := Outgoing.sqrt_radius_growth ht
    (fun v hv => hode v hv.1)
    (fun v hv => (by linarith [hinit.trans (hmono hzero hv.1 hv.1)] : 2 ≤ r v))
  exact ⟨by linarith [hgrowth.1], by linarith [hgrowth.2], hrt⟩

/-- Exact pair geometry turns square-root radius growth into midpoint growth
and convergence of the squared pair length to one. -/
theorem pair_geometry_bounds {z w : Plane} {Q : ℝ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hA : A z w = 1)
    (hV : ActualSaddle.V z w = 0) (hC : 0 < C z w) (hR : 16 ≤ R z w)
    (hQ : 0 < Q) (hlo : Q / 2 ≤ Real.sqrt (R z w))
    (hhi : Real.sqrt (R z w) ≤ 3 * Q) :
    Q / 4 ≤ ‖Outgoing.pairMidpoint z w‖ ∧
      ‖Outgoing.pairMidpoint z w‖ ≤ 3 * Q ∧
        1 ≤ ‖Outgoing.pairVector z w‖ ^ 2 ∧
          ‖Outgoing.pairVector z w‖ ^ 2 ≤ 1 + 4 / Q ^ 2 := by
  obtain ⟨hd, hm, _, _⟩ := Outgoing.pair_geometry hz hw hA hV hC
  have hr : 0 < R z w := by linarith
  have hs := Real.sqrt_nonneg (R z w)
  have hs2 := Real.sq_sqrt hr.le
  have hS := Real.sqrt_nonneg (1 + R z w ^ 2)
  have hS2 := Real.sq_sqrt (show 0 ≤ 1 + R z w ^ 2 by positivity)
  have hSlo : R z w ≤ Real.sqrt (1 + R z w ^ 2) := by nlinarith
  have hShi : Real.sqrt (1 + R z w ^ 2) ≤ R z w + 1 := by nlinarith
  have hmnonneg := norm_nonneg (Outgoing.pairMidpoint z w)
  have hmlow : Real.sqrt (R z w) / 2 ≤ ‖Outgoing.pairMidpoint z w‖ := by nlinarith
  have hmhigh : ‖Outgoing.pairMidpoint z w‖ ≤ Real.sqrt (R z w) := by nlinarith
  have hdlo : 1 ≤ ‖Outgoing.pairVector z w‖ ^ 2 := by linarith
  have hQsq : Q ^ 2 ≤ 4 * R z w := by nlinarith
  have hdprod : (‖Outgoing.pairVector z w‖ ^ 2 - 1) * R z w ≤ 1 := by
    have hcancel : (Real.sqrt (1 + R z w ^ 2) - R z w) *
        (Real.sqrt (1 + R z w ^ 2) + R z w) = 1 := by nlinarith
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hSlo) hS]
  have hprod := mul_le_mul_of_nonneg_left hQsq (by linarith :
    0 ≤ ‖Outgoing.pairVector z w‖ ^ 2 - 1)
  have htail : ‖Outgoing.pairVector z w‖ ^ 2 - 1 ≤ 4 / Q ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hQ)).mpr (by nlinarith)
  exact ⟨by linarith, hmhigh.trans hhi, hdlo, by linarith⟩

/-- The actual trajectory, with only initial branch conditions, has the
source's time growth, pair-length bound, and cubic/quadratic velocity decay. -/
theorem time_estimates {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    ∀ t ∈ Ici 0, (K + t) / 2 ≤ Real.sqrt (R (u t).1 (u t).2) ∧
      Real.sqrt (R (u t).1 (u t).2) ≤ 3 * (K + t) ∧
      (K + t) / 4 ≤ ‖midpoint u t‖ ∧ ‖midpoint u t‖ ≤ 3 * (K + t) ∧
      1 ≤ ‖vector u t‖ ^ 2 ∧ ‖vector u t‖ ^ 2 ≤ 1 + 4 / (K + t) ^ 2 ∧
      ‖vectorVelocity u t‖ ≤ 512 / (K + t) ^ 3 ∧
      ‖midpointVelocity u t + kernel (vector u t)‖ ≤ 32 / (K + t) ^ 2 := by
  have ht₀ : (0 : ℝ) ∈ Ioi a := ha
  have htime (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Ioi a := ha.trans_le ht
  have hb := BranchInvariant.positive_branch_state isOpen_Ioi isPreconnected_Ioi ht₀
    hu hfree hA₀ hV₀ hU₀ hC₀
  have hr := GlobalOutgoing.actual_radial_equation isOpen_Ioi isPreconnected_Ioi ht₀
    hu hfree hA₀ hV₀ hU₀ hC₀
  have hg := radius_time_growth hK (fun t ht => (hr t (htime t ht)).1)
    (fun t ht => (hr t (htime t ht)).2.2) hR₀
  intro t ht
  have htpos : 0 ≤ t := ht
  have hQ : 0 < K + t := by linarith
  obtain ⟨hAt, hVt, _, _, hCt, _⟩ := hb t (htime t ht)
  have hf := hfree t (htime t ht)
  have hgeom := pair_geometry_bounds hf.1 hf.2.1 hAt hVt hCt (hg t ht).2.2
    hQ (hg t ht).1 (hg t ht).2.1
  have hd := Outgoing.branch_pair_velocity_decay hf.1 hf.2.1 hAt hVt hCt (hg t ht).2.2
  have hmlow : (K + t) / 4 ≤ ‖midpoint u t‖ := hgeom.1
  have hmpos : 0 < ‖midpoint u t‖ := (div_pos hQ (by norm_num)).trans_le hgeom.1
  have hcube : (K + t) ^ 3 ≤ 64 * ‖midpoint u t‖ ^ 3 := by
    have := pow_le_pow_left₀ hQ.le (by linarith [hmlow] :
      K + t ≤ 4 * ‖midpoint u t‖) 3
    nlinarith [this]
  have hsquare : (K + t) ^ 2 ≤ 16 * ‖midpoint u t‖ ^ 2 := by
    have := pow_le_pow_left₀ hQ.le (by linarith [hmlow] :
      K + t ≤ 4 * ‖midpoint u t‖) 2
    nlinarith [this]
  refine ⟨(hg t ht).1, (hg t ht).2.1, hgeom.1, hgeom.2.1, hgeom.2.2.1,
    hgeom.2.2.2, hd.1.trans ?_, hd.2.trans ?_⟩
  · apply (div_le_div_iff₀ (pow_pos hmpos 3) (pow_pos hQ 3)).mpr
    nlinarith
  · apply (div_le_div_iff₀ (sq_pos_of_pos hmpos) (sq_pos_of_pos hQ)).mpr
    nlinarith

/-- The elementary translated power integral, using mathlib's improper FTC. -/
theorem integral_shift_rpow {p K s : ℝ} (hp : p < -1) (hKs : 0 < K + s) :
    (∫ t in Ioi s, (t + K) ^ p) = -(s + K) ^ (p + 1) / (p + 1) := by
  have hd : ∀ t ∈ Ici s,
      HasDerivAt (fun v => (v + K) ^ (p + 1) / (p + 1)) ((t + K) ^ p) t := by
    intro t ht
    convert! (((hasDerivAt_id t).add_const K).rpow_const _).div_const _ using 1
    · simp [show p + 1 ≠ 0 by linarith]
    · left
      change t + K ≠ 0
      have := mem_Ici.mp ht
      linarith
  have htend : Tendsto (fun t => (t + K) ^ (p + 1) / (p + 1)) atTop
      (𝓝 (0 / (p + 1))) := by
    rw [← neg_neg (p + 1)]
    exact ((tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ K tendsto_id)).div_const _
  convert! integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_add_rpow_Ioi_of_lt hp (by linarith)) htend using 1
  simp only [zero_div, zero_sub, neg_div]

theorem integrable_decay {K s : ℝ} {n : ℕ} (hKs : 0 < K + s) (hn : 1 < n) :
    IntegrableOn (fun t : ℝ => 1 / (K + t) ^ n) (Ioi s) := by
  have hnreal : 1 < (n : ℝ) := by exact_mod_cast hn
  have h := integrableOn_add_rpow_Ioi_of_lt (a := -(n : ℝ)) (m := K) (c := s)
    (by linarith) (by linarith)
  simpa [Real.rpow_neg, Real.rpow_natCast, one_div, add_comm] using h

theorem integral_decay_three {K s : ℝ} (hKs : 0 < K + s) :
    (∫ t in Ioi s, 1 / (K + t) ^ 3) = 1 / (2 * (K + s) ^ 2) := by
  have h := integral_shift_rpow (p := -3) (by norm_num) hKs
  norm_num [Real.rpow_neg_ofNat, zpow_neg, add_comm, one_div] at h ⊢
  rw [h]
  ring

theorem integral_decay_two {K s : ℝ} (hKs : 0 < K + s) :
    (∫ t in Ioi s, 1 / (K + t) ^ 2) = 1 / (K + s) := by
  have h := integral_shift_rpow (p := -2) (by norm_num) hKs
  norm_num [Real.rpow_neg_ofNat, zpow_neg, add_comm, one_div] at h
  simpa only [one_div, Real.rpow_neg_one] using h

theorem decay_tendsto_zero (K : ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℝ => 1 / (K + t) ^ n) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def, id_eq] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by omega : n ≠ 0)).comp
      (tendsto_atTop_add_const_left _ K tendsto_id))

theorem hasDerivAt_vector {u : ℝ → VortexState} {t : ℝ}
    (hu : HasDerivAt u (isolatedField (u t)) t) :
    HasDerivAt (vector u) (vectorVelocity u t) t := by
  have hz : HasDerivAt (fun v => (u v).1) (positiveVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hu.hasFDerivAt.fst.hasDerivAt
  have hw : HasDerivAt (fun v => (u v).2) (negativeVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hu.hasFDerivAt.snd.hasDerivAt
  exact hz.sub hw

theorem hasDerivAt_midpoint {u : ℝ → VortexState} {t : ℝ}
    (hu : HasDerivAt u (isolatedField (u t)) t) :
    HasDerivAt (midpoint u) (midpointVelocity u t) t := by
  have hz : HasDerivAt (fun v => (u v).1) (positiveVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hu.hasFDerivAt.fst.hasDerivAt
  have hw : HasDerivAt (fun v => (u v).2) (negativeVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hu.hasFDerivAt.snd.hasDerivAt
  exact (hz.add hw).div_const 2

theorem continuousOn_velocities {s : Set ℝ} {u : ℝ → VortexState}
    (hu : ∀ t ∈ s, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ s, u t ∈ collisionFree) :
    ContinuousOn (vectorVelocity u) s ∧ ContinuousOn (midpointVelocity u) s := by
  have hF (t : ℝ) (ht : t ∈ s) : ContinuousAt (fun v => isolatedField (u v)) t :=
    (isolatedField_contDiffAt (hfree t ht)).continuousAt.comp (hu t ht).continuousAt
  exact ⟨fun t ht => ((hF t ht).fst.sub (hF t ht).snd).continuousWithinAt,
    fun t ht => ((hF t ht).fst.add (hF t ht).snd).div_const 2 |>.continuousWithinAt⟩

/-- Decay domination is used only as an analytic helper; the actual orbit
supplies this bound through `time_estimates`. -/
theorem integrable_of_decay {v : ℝ → Plane} {K C : ℝ} {n : ℕ}
    (hK : 0 < K) (hn : 1 < n) (hv : ContinuousOn v (Ici 0))
    (hbound : ∀ t ∈ Ici 0, ‖v t‖ ≤ C / (K + t) ^ n) :
    IntegrableOn v (Ioi 0) := by
  have hmajor : IntegrableOn (fun t : ℝ => C / (K + t) ^ n) (Ioi 0) := by
    simpa [IntegrableOn, div_eq_mul_inv] using
      (integrable_decay (K := K) (s := 0) (n := n) (by simpa using hK) hn).const_mul C
  apply hmajor.mono' ((hv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hbound t (show 0 < t from ht).le

/-- Integrable actual derivatives give a genuine limit, its source integral
formula, and the exact tail identity at every nonnegative time. -/
theorem tendsto_integral_limit_and_tail {f v : ℝ → Plane}
    (hd : ∀ t ∈ Ici 0, HasDerivAt f (v t) t) (hv : IntegrableOn v (Ioi 0)) :
    Tendsto f atTop (𝓝 (f 0 + ∫ t in Ioi 0, v t)) ∧
      ∀ s ∈ Ici 0, (f 0 + ∫ t in Ioi 0, v t) - f s = ∫ t in Ioi s, v t := by
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hd t (show 0 < t from ht).le) hv
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hd hv hlim
  have hvalue : limUnder atTop f = f 0 + ∫ t in Ioi 0, v t := by rw [hFTC]; abel
  refine ⟨hvalue ▸ hlim, ?_⟩
  intro s hs
  have htail := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hd t (hs.trans (show s ≤ t from ht)))
    (hv.mono_set (Ioi_subset_Ioi hs)) hlim
  simpa only [hvalue] using htail.symm

/-- The first source integral converges absolutely, its limit has unit norm,
and its tail has the stated quadratic rate, for the actual outgoing orbit. -/
theorem vector_asymptotics {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    IntegrableOn (vectorVelocity u) (Ioi 0) ∧
      Tendsto (vector u) atTop (𝓝 (vectorLimit u)) ∧
      ‖vectorLimit u‖ = 1 ∧ ‖outDirection u‖ = 1 ∧
      vectorLimit u = perp (outDirection u) ∧
        ∀ t ∈ Ici 0, ‖vector u t - vectorLimit u‖ ≤ 256 / (K + t) ^ 2 := by
  have hKpos : 0 < K := by linarith
  have he := time_estimates ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  have htime (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Ioi a := ha.trans_le ht
  have hc := (continuousOn_velocities hu hfree).1.mono htime
  have hd (t : ℝ) (ht : t ∈ Ici 0) := hasDerivAt_vector (hu t (htime t ht))
  have hv := integrable_of_decay hKpos (by norm_num : 1 < (3 : ℕ)) hc
    (fun t ht => (he t ht).2.2.2.2.2.2.1)
  have hLT := tendsto_integral_limit_and_tail hd hv
  have hlim : Tendsto (vector u) atTop (𝓝 (vectorLimit u)) := hLT.1
  have hz : Tendsto (fun t => ‖vector u t‖ ^ 2 - 1) atTop (𝓝 0) := by
    have hdec := (decay_tendsto_zero K (by norm_num : 0 < (2 : ℕ))).const_mul 4
    apply squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hdec)
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      exact sub_nonneg.mpr (he t ht).2.2.2.2.1
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      have hh := (he t ht).2.2.2.2.2.1
      rw [mul_one_div]
      linarith
  have hsq : ‖vectorLimit u‖ ^ 2 - 1 = 0 :=
    tendsto_nhds_unique ((hlim.norm.pow 2).sub_const 1) hz
  have hunit : ‖vectorLimit u‖ = 1 := by nlinarith [norm_nonneg (vectorLimit u)]
  have heunit : ‖outDirection u‖ = 1 := by
    rw [outDirection, norm_neg, norm_kernel, hunit, inv_one]
  have hk : kernel (vectorLimit u) = perp (vectorLimit u) := by
    simp [kernel, Complex.normSq_eq_norm_sq, hunit]
  have hperp : vectorLimit u = perp (outDirection u) := by simp [outDirection, hk]
  refine ⟨hv, hlim, hunit, heunit, hperp, ?_⟩
  intro s hs
  have hKs : 0 < K + s := hKpos.trans_le (le_add_of_nonneg_right hs)
  have hmajor : IntegrableOn (fun t : ℝ => 512 / (K + t) ^ 3) (Ioi s) := by
    simpa [IntegrableOn, div_eq_mul_inv] using
      (integrable_decay (K := K) (s := s) (n := 3) hKs (by norm_num)).const_mul 512
  calc
    ‖vector u s - vectorLimit u‖ = ‖vectorLimit u - vector u s‖ := norm_sub_rev _ _
    _ = ‖∫ t in Ioi s, vectorVelocity u t‖ := by rw [← hLT.2 s hs]; rfl
    _ ≤ ∫ t in Ioi s, 512 / (K + t) ^ 3 := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (he t (hs.trans (show s < t from ht).le)).2.2.2.2.2.2.1
    _ = 256 / (K + s) ^ 2 := by
      have heq : (fun t : ℝ => 512 / (K + t) ^ 3) =
          (fun t => 512 * (1 / (K + t) ^ 3)) := by funext t; ring
      rw [heq, integral_const_mul, integral_decay_three hKs]
      field_simp
      ring

/-- The second source integral converges absolutely. The midpoint's departure
from its limiting straight line has the source's inverse-time rate. -/
theorem midpoint_asymptotics {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    IntegrableOn (fun t => midpointVelocity u t - outDirection u) (Ioi 0) ∧
      Tendsto (fun t => midpoint u t - t • outDirection u) atTop (𝓝 (midpointLimit u)) ∧
      (∀ t ∈ Ici 0, ‖midpointVelocity u t - outDirection u‖ ≤ 288 / (K + t) ^ 2) ∧
        ∀ t ∈ Ici 0, ‖midpoint u t - t • outDirection u - midpointLimit u‖ ≤ 288 / (K + t) := by
  have hKpos : 0 < K := by linarith
  have he := time_estimates ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  obtain ⟨_, _, hDunit, _, _, hDtail⟩ := vector_asymptotics ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  have htime (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Ioi a := ha.trans_le ht
  have hbound (t : ℝ) (ht : t ∈ Ici 0) :
      ‖midpointVelocity u t - outDirection u‖ ≤ 288 / (K + t) ^ 2 := by
    have hlen : 1 ≤ ‖vector u t‖ := by
      have hh := (he t ht).2.2.2.2.1
      nlinarith [norm_nonneg (vector u t)]
    have hkernel : ‖kernel (vectorLimit u) - kernel (vector u t)‖ ≤ 256 / (K + t) ^ 2 :=
      (norm_kernel_sub_le_of_one_le hDunit.ge hlen).trans
        (by rw [norm_sub_rev]; exact hDtail t ht)
    calc
      ‖midpointVelocity u t - outDirection u‖ =
          ‖(midpointVelocity u t + kernel (vector u t)) +
            (kernel (vectorLimit u) - kernel (vector u t))‖ := by
        congr 1
        unfold outDirection
        ring
      _ ≤ ‖midpointVelocity u t + kernel (vector u t)‖ +
          ‖kernel (vectorLimit u) - kernel (vector u t)‖ := norm_add_le _ _
      _ ≤ 32 / (K + t) ^ 2 + 256 / (K + t) ^ 2 :=
        add_le_add (he t ht).2.2.2.2.2.2.2 hkernel
      _ = 288 / (K + t) ^ 2 := by ring
  have hc := ((continuousOn_velocities hu hfree).2.mono htime).sub
    (continuousOn_const (c := outDirection u))
  have hint := integrable_of_decay hKpos (by norm_num : 1 < (2 : ℕ)) hc hbound
  have hd (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun s => midpoint u s - s • outDirection u)
        (midpointVelocity u t - outDirection u) t := by
    have hlinear : HasDerivAt (fun s : ℝ => s • outDirection u) (outDirection u) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (outDirection u)
    exact (hasDerivAt_midpoint (hu t (htime t ht))).sub hlinear
  have hLT := tendsto_integral_limit_and_tail hd hint
  have hlim : Tendsto (fun t => midpoint u t - t • outDirection u) atTop
      (𝓝 (midpointLimit u)) := by
    simpa only [zero_smul, sub_zero, midpointLimit] using hLT.1
  refine ⟨hint, hlim, hbound, ?_⟩
  intro s hs
  have hKs : 0 < K + s := hKpos.trans_le (le_add_of_nonneg_right hs)
  have hmajor : IntegrableOn (fun t : ℝ => 288 / (K + t) ^ 2) (Ioi s) := by
    simpa [IntegrableOn, div_eq_mul_inv] using
      (integrable_decay (K := K) (s := s) (n := 2) hKs (by norm_num)).const_mul 288
  have htail : midpointLimit u - (midpoint u s - s • outDirection u) =
      ∫ t in Ioi s, midpointVelocity u t - outDirection u := by
    simpa only [zero_smul, sub_zero, midpointLimit] using hLT.2 s hs
  calc
    ‖midpoint u s - s • outDirection u - midpointLimit u‖ =
        ‖midpointLimit u - (midpoint u s - s • outDirection u)‖ := norm_sub_rev _ _
    _ = ‖∫ t in Ioi s, midpointVelocity u t - outDirection u‖ := by rw [htail]
    _ ≤ ∫ t in Ioi s, 288 / (K + t) ^ 2 := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound t (hs.trans (show s < t from ht).le)
    _ = 288 / (K + s) := by
      have heq : (fun t : ℝ => 288 / (K + t) ^ 2) =
          (fun t => 288 * (1 / (K + t) ^ 2)) := by funext t; ring
      rw [heq, integral_const_mul, integral_decay_two hKs]
      ring

/-- The exact limiting vectors (2.9) and both rates (2.10), for the actual
global outgoing branch at its fixed section. Neighborhood stability and the
exit-direction map in the rest of Proposition 2.2 are not asserted. -/
theorem outgoing_asymptotics {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    IntegrableOn (vectorVelocity u) (Ioi 0) ∧
      IntegrableOn (fun t => midpointVelocity u t - outDirection u) (Ioi 0) ∧
      Tendsto (vector u) atTop (𝓝 (vectorLimit u)) ∧
      Tendsto (fun t => midpoint u t - t • outDirection u) atTop (𝓝 (midpointLimit u)) ∧
      ‖vectorLimit u‖ = 1 ∧ ‖outDirection u‖ = 1 ∧
      vectorLimit u = perp (outDirection u) ∧
        ∀ t ∈ Ici 0, ‖vector u t - perp (outDirection u)‖ ≤ 256 / (K + t) ^ 2 ∧
          ‖midpoint u t - t • outDirection u - midpointLimit u‖ ≤ 288 / (K + t) := by
  obtain ⟨hdint, hdlim, hdunit, heunit, hperp, hdtail⟩ :=
    vector_asymptotics ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  obtain ⟨hmint, hmlim, _, hmtail⟩ :=
    midpoint_asymptotics ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  exact ⟨hdint, hmint, hdlim, hmlim, hdunit, heunit, hperp,
    fun t ht => ⟨by rw [← hperp]; exact hdtail t ht, hmtail t ht⟩⟩

/-- Source (2.9)–(2.10) for an orbit constructed from the exact original
section data U=h,V=0,A=1, with its fixed common rotation θ. The time shift is
the proved unique crossing of R=8K² on that same orbit. -/
theorem exists_source_asymptotics (h θ K : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16)
    (hK : 16 ≤ K) :
    ∃ u : ℝ → VortexState, u 0 = Outgoing.initialState h θ ∧
      (∀ t ∈ Ici 0, u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      ∃ T > 0, R (u T).1 (u T).2 = 8 * K ^ 2 ∧
      (let v : ℝ → VortexState := fun s => u (T + s)
       IntegrableOn (vectorVelocity v) (Ioi 0) ∧
         IntegrableOn (fun t => midpointVelocity v t - outDirection v) (Ioi 0) ∧
         Tendsto (vector v) atTop (𝓝 (vectorLimit v)) ∧
         Tendsto (fun t => midpoint v t - t • outDirection v) atTop (𝓝 (midpointLimit v)) ∧
         ‖vectorLimit v‖ = 1 ∧ ‖outDirection v‖ = 1 ∧
         vectorLimit v = perp (outDirection v) ∧
           ∀ t ∈ Ici 0, ‖vector v t - perp (outDirection v)‖ ≤ 256 / (K + t) ^ 2 ∧
             ‖midpoint v t - t • outDirection v - midpointLimit v‖ ≤ 288 / (K + t)) := by
  obtain ⟨ε, hε, u, hu₀, hu, _, _, _, _, hsections⟩ :=
    GlobalOutgoing.exists_source_orbit h θ hh hhsmall
  have hsnonneg := Real.sqrt_nonneg (h ^ 2 + 16)
  have hsq := Real.sq_sqrt (show 0 ≤ h ^ 2 + 16 by positivity)
  have hsbound : Real.sqrt (h ^ 2 + 16) < 5 := by nlinarith
  have hsum : h + Real.sqrt (h ^ 2 + 16) < 8 := by linarith
  have hsum2 : (h + Real.sqrt (h ^ 2 + 16)) ^ 2 < 64 := by
    nlinarith only [(sq_lt_sq₀ (show 0 ≤ h + Real.sqrt (h ^ 2 + 16) by positivity)
      (show (0 : ℝ) ≤ 8 by norm_num)).mpr hsum]
  have hRh : Outgoing.initialRadius h < 4 := by unfold Outgoing.initialRadius; nlinarith
  have hrout : Outgoing.initialRadius h < 8 * K ^ 2 := by nlinarith
  obtain ⟨T, hT, hRT, _, _, _⟩ := hsections (8 * K ^ 2) hrout
  let a : ℝ := -ε - T
  let v : ℝ → VortexState := fun s => u (T + s)
  have ha : a < 0 := by dsimp only [a]; linarith
  have hshift (s : ℝ) (hs : s ∈ Ioi a) : T + s ∈ Ioi (-ε) := by
    change a < s at hs
    dsimp only [a] at hs
    change -ε < T + s
    linarith
  have hv (s : ℝ) (hs : s ∈ Ioi a) : HasDerivAt v (isolatedField (v s)) s := by
    have hd := (hu (T + s) (hshift s hs)).2.1.scomp s ((hasDerivAt_id s).const_add T)
    simpa only [v, Function.comp_def, id_eq, one_smul] using hd
  have hvfree (s : ℝ) (hs : s ∈ Ioi a) : v s ∈ collisionFree :=
    (hu (T + s) (hshift s hs)).1
  have hTT : T ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans hT
  obtain ⟨_, _, hAt, hVt, hUt, _, hCt, _⟩ := hu T hTT
  have hAv : A (v 0).1 (v 0).2 = 1 := by simpa only [v, add_zero] using hAt
  have hVv : ActualSaddle.V (v 0).1 (v 0).2 = 0 := by simpa only [v, add_zero] using hVt
  have hUv : 0 < ActualSaddle.U (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hUt
  have hCv : 0 < C (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hCt
  have hRv : R (v 0).1 (v 0).2 = 8 * K ^ 2 := by simpa only [v, add_zero] using hRT
  refine ⟨u, hu₀, ?_, T, hT, hRT, ?_⟩
  · intro t ht
    have htu : t ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans_le ht
    exact ⟨(hu t htu).1, (hu t htu).2.1⟩
  · exact outgoing_asymptotics ha hK hv hvfree hAv hVv hUv hCv hRv

end EulerLean.Vortex.OutgoingAsymptotics
