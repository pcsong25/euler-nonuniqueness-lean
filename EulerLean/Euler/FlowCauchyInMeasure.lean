import EulerLean.Euler.InverseFlowConvergence

/-!
# Noncircular uniform Cauchy control of approximate flow maps

Source PDF65-66. Every map here belongs to an ACTUAL approximate interval RLF.
There is NO limiting flow input. Genuine joint weak-Jacobian Lq/time-L1 bounds,
a common spacetime speed and local drift-L1 Cauchy costs give logarithmic
bounds for each pair of actual approximate flows and their constructed
backward maps. The actual inverse endpoints agree a.e. with the SAME given
inverses. All tested log integrals are genuinely L1 before raw Markov.

A positive logarithmic scale is chosen once for the prescribed tolerances;
then the actual drift Cauchy property supplies ONE index before both map
indices, ALL terminal times, and BOTH forward/inverse exceptional sets.
There is no uncountable intersection of spatial null sets.

The second theorem derives pairwise norm-integrability and the Cauchy cost
from genuine local drift L1 convergence to any field v. That field is not
assumed to have a flow, regularity, measurability or a bounded vorticity.
Actual joint measurability of the approximate fields and a true scalar L1
majorant supply every pairwise measurability/integrability guard before
Fubini and the triangle estimate. No limiting-RLF or map-convergence oracle
is supplied. Constructing complete-space map limits, MP, inverse identities
and the limiting ODE remains separate.
-/

noncomputable section
namespace EulerLean.Euler.FlowCauchyInMeasure
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

/-- Noncircular map compactness: only the actual approximate forward RLFs exist.
The limiting drift/flow is not an input. -/
theorem uniform_cauchy {T U R K : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    {un : ℕ → ℝ → Plane → Plane} {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane}
    {Xn Yn : ℕ → ℝ → Plane → Plane}
    (hfn : ∀ n, Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    {q : ℝ} (hq : 1 < q)
    (hum : ∀ n, AEStronglyMeasurable (Function.uncurry (un n))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hJm : ∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hweak : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t))
    (hJq : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hJNI : ∀ n, Integrable (fun t ↦ (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hJB : ∀ n, (∫ t in Icc 0 T, (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K)
    (hspeed : ∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖un n z.1 z.2‖ ≤ U)
    (hlocal : ∀ n m, Integrable (fun z : ℝ × Plane ↦ ‖un n z.1 z.2-un m z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0 : Plane) (R+U*T)))))
    (hCauchy : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      BackwardFlowConvergence.localError T (R+U*T) (un n) (un m) < δ) :
    ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      volume.restrict (ball (0 : Plane) R) {z | ε < ‖Xn n t z-Xn m t z‖} < ENNReal.ofReal η ∧
      volume.restrict (ball (0 : Plane) R) {z | ε < ‖Yn n t z-Yn m t z‖} < ENNReal.ofReal η := by
  let A : ℝ := 64 * FlowPathCosts.ballFactor q R * PlaneMaximal.normConstant q
  let C : ℝ := A*K
  let ν : Measure Plane := volume.restrict (ball (0 : Plane) R)
  have hA : 0 ≤ A := mul_nonneg (by dsimp only [A, FlowPathCosts.ballFactor]; positivity)
    (PlaneMaximal.normConstant_pos hq).le
  have hup (n : ℕ) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), MemLp (un n t) ⊤ volume := by
    filter_upwards [(hum n).prodMk_left, ae_ae_of_ae_prod (hspeed n)] with t hm hb
    exact memLp_top_of_bound hm U hb
  have hlogs (n m : ℕ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun z ↦ Real.log (1+‖Xn n t z-Xn m t z‖/δ)) ν ∧
      (∫ z, Real.log (1+‖Xn n t z-Xn m t z‖/δ) ∂ν) ≤
        C+BackwardFlowConvergence.localError T (R+U*T) (un n) (un m)/δ ∧
      Integrable (fun z ↦ Real.log (1+‖Yn n t z-Yn m t z‖/δ)) ν ∧
      (∫ z, Real.log (1+‖Yn n t z-Yn m t z‖/δ) ∂ν) ≤
        C+BackwardFlowConvergence.localError T (R+U*T) (un n) (un m)/δ := by
    have hb (r : ℝ) (hr : r ≤ A*(∫ s in Icc 0 T,
        (eLpNorm (Jn n s) (ENNReal.ofReal q) volume).toReal) +
        δ⁻¹*BackwardFlowConvergence.localError T (R+U*T) (un n) (un m)) :
        r ≤ C+BackwardFlowConvergence.localError T (R+U*T) (un n) (un m)/δ := by
      apply hr.trans
      convert add_le_add_right (mul_le_mul_of_nonneg_left (hJB n) hA)
        (δ⁻¹*BackwardFlowConvergence.localError T (R+U*T) (un n) (un m)) using 1 <;>
        (try dsimp only [C]) <;> ring
    have hF := IntervalLogarithmicFlowEstimate.integral_log_le hT hU hδ (hfn n) (hfn m)
      le_top hq (hum n) (hJm n) (hweak n) (hup n) (hJq n) (hJNI n) (hspeed m) (hlocal n m) t ht
    have hfamilies (τ : ℝ) (hτ : τ ∈ Icc 0 T) :=
      And.intro (BackwardRegularFlow.regularFlow hT hU (hfn n) (hspeed n) hτ)
        (BackwardRegularFlow.regularFlow hT hU (hfn m) (hspeed m) hτ)
    have hI := UniformBackwardLogEstimate.integral_log_le hU hδ hfamilies le_top hq
      (hum n) (hJm n) (hweak n) (hup n) (hJq n) (hJNI n) (hspeed m) (hlocal n m) t ht
    have heq : (fun z ↦ Real.log (1+‖BackwardRegularFlow.backward (Xn n) (Yn n) t t z-
        BackwardRegularFlow.backward (Xn m) (Yn m) t t z‖/δ)) =ᵐ[ν]
        (fun z ↦ Real.log (1+‖Yn n t z-Yn m t z‖/δ)) := by
      filter_upwards [(BackwardRegularFlow.endpoint_eq_inverse (hfn n) ht).filter_mono
          (ae_mono Measure.restrict_le_self),
        (BackwardRegularFlow.endpoint_eq_inverse (hfn m) ht).filter_mono
          (ae_mono Measure.restrict_le_self)] with z hn hm
      rw [hn, hm]
    refine ⟨hF.1, hb _ hF.2, hI.1.congr heq, ?_⟩
    rw [← integral_congr_ae heq]
    exact hb _ hI.2
  intro ε hε η hη
  let a : ℕ → ℝ := fun k ↦ ((k:ℝ)+1)⁻¹
  have ha (k : ℕ) : 0 < a k := by dsimp only [a]; positivity
  have halim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hz : Tendsto (fun k ↦ (C+1)/Real.log (1+ε/a k)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (LogarithmicMarkov.tendsto_inverse_log ha halim hε).const_mul (C+1)
  obtain ⟨k, hk⟩ := (hz.eventually (gt_mem_nhds hη)).exists
  obtain ⟨N, hN⟩ := hCauchy (a k) (ha k)
  refine ⟨N, fun n hn m hm t ht ↦ ?_⟩
  have hD := hN n hn m hm
  have hlog := hlogs n m (ha k) t ht
  have hsmall {F G : Plane → Plane} (hFm : Measurable F) (hGm : Measurable G)
      (hi : Integrable (fun z ↦ Real.log (1+‖F z-G z‖/a k)) ν)
      (hb : (∫ z, Real.log (1+‖F z-G z‖/a k) ∂ν) ≤
        C+BackwardFlowConvergence.localError T (R+U*T) (un n) (un m)/a k) :
      ν {z | ε < ‖F z-G z‖} < ENNReal.ofReal η := by
    have hreal : (∫ z, Real.log (1+‖F z-G z‖/a k) ∂ν) ≤ C+1 :=
      hb.trans (add_le_add le_rfl ((div_lt_one (ha k)).mpr hD).le)
    have hraw : (∫⁻ z, ENNReal.ofReal (Real.log (1+‖F z-G z‖/a k)) ∂ν) ≤ ENNReal.ofReal (C+1) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z ↦
        Real.log_nonneg (by have := div_nonneg (norm_nonneg (F z-G z)) (ha k).le; linarith))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hm := (LogarithmicMarkov.measure_gap_le (hFm.sub hGm).norm.aemeasurable (ha k) hε).trans
      (ENNReal.div_le_div_right hraw _)
    rw [← ENNReal.ofReal_div_of_pos (LogarithmicMarkov.log_threshold_pos (ha k) hε)] at hm
    exact hm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hk)
  exact ⟨hsmall ((hfn n).inverse_at t ht).measurePreserving.measurable
      ((hfn m).inverse_at t ht).measurePreserving.measurable hlog.1 hlog.2.1,
    hsmall ((hfn n).inverse_at t ht).measurable_inverse
      ((hfn m).inverse_at t ht).measurable_inverse hlog.2.2.1 hlog.2.2.2⟩

/-- Genuine local drift L1 convergence, without ANY limiting flow, discharges
the pairwise integrabilities and Cauchy costs before the noncircular map theorem. -/
theorem uniform_cauchy_of_local_convergence {T U R K : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    {un : ℕ → ℝ → Plane → Plane} {v : ℝ → Plane → Plane} {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane}
    {Xn Yn : ℕ → ℝ → Plane → Plane}
    (hfn : ∀ n, Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    {q : ℝ} (hq : 1 < q)
    (hum : ∀ n, AEStronglyMeasurable (Function.uncurry (un n))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hJm : ∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hweak : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t))
    (hJq : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hJNI : ∀ n, Integrable (fun t ↦ (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hJB : ∀ n, (∫ t in Icc 0 T, (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K)
    (hspeed : ∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖un n z.1 z.2‖ ≤ U)
    (hlocal : ∀ n, Integrable (fun z : ℝ × Plane ↦ ‖un n z.1 z.2-v z.1 z.2‖)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0 : Plane) (R+U*T)))))
    (herror : Tendsto (fun n ↦ BackwardFlowConvergence.localError T (R+U*T) (un n) v) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      volume.restrict (ball (0 : Plane) R) {z | ε < ‖Xn n t z-Xn m t z‖} < ENNReal.ofReal η ∧
      volume.restrict (ball (0 : Plane) R) {z | ε < ‖Yn n t z-Yn m t z‖} < ENNReal.ofReal η := by
  let μ : Measure (ℝ × Plane) := ((volume : Measure ℝ).restrict (Icc 0 T)).prod
    (volume.restrict (ball (0 : Plane) (R+U*T)))
  have htri (n m : ℕ) (z : ℝ × Plane) : ‖un n z.1 z.2-un m z.1 z.2‖ ≤
      ‖un n z.1 z.2-v z.1 z.2‖+‖un m z.1 z.2-v z.1 z.2‖ := by
    calc
      _ ≤ ‖un n z.1 z.2-v z.1 z.2‖+‖v z.1 z.2-un m z.1 z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by rw [norm_sub_rev (v z.1 z.2) (un m z.1 z.2)]
  have hp (n m : ℕ) : Integrable (fun z : ℝ × Plane ↦ ‖un n z.1 z.2-un m z.1 z.2‖) μ := by
    apply ((hlocal n).add (hlocal m)).mono'
      (((hum n).sub (hum m)).norm.mono_measure (Measure.prod_mono
        (show (volume : Measure ℝ).restrict (Icc 0 T) ≤ volume.restrict (Icc 0 T) from le_rfl)
        Measure.restrict_le_self))
    exact Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs, abs_norm, Pi.sub_apply, Pi.add_apply, Function.uncurry]
        using htri n m z
  have hb (n m : ℕ) : BackwardFlowConvergence.localError T (R+U*T) (un n) (un m) ≤
      BackwardFlowConvergence.localError T (R+U*T) (un n) v+
        BackwardFlowConvergence.localError T (R+U*T) (un m) v := by
    have hi := integral_mono (hp n m) ((hlocal n).add (hlocal m)) (htri n m)
    change (∫ z, ‖un n z.1 z.2-un m z.1 z.2‖ ∂μ) ≤
      ∫ z, ‖un n z.1 z.2-v z.1 z.2‖+‖un m z.1 z.2-v z.1 z.2‖ ∂μ at hi
    rw [integral_add (hlocal n) (hlocal m)] at hi
    rw [integral_prod _ (hp n m), integral_prod _ (hlocal n), integral_prod _ (hlocal m)] at hi
    exact hi
  apply uniform_cauchy hT hU hfn hq hum hJm hweak hJq hJNI hJB hspeed hp
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (herror.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hdn := hN n hn
  have hdm := hN m hm
  exact (hb n m).trans_lt (by linarith)

end EulerLean.Euler.FlowCauchyInMeasure
