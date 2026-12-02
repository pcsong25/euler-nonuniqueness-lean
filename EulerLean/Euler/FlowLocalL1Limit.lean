import EulerLean.Euler.FlowCauchyInMeasure
import EulerLean.Euler.BoundedMapCauchy

/-!
# Actual forward-flow local L1 time-path limit without a limiting flow

Every approximate map belongs to a genuine interval RLF. Actual spacetime
speed and the proved AC displacement give finite-ball image bounds and hence
actual finite L1 slices. True common-label all-pair-time Lipschitz control
supplies continuous L1 paths with a common constant. The genuine Sobolev/log
argument derives uniform Cauchy-in-measure for these SAME forward maps from
local drift L1 convergence, without any limiting RLF or map input.

The complete space C([0,T],L1(B_R)) then constructs ONE whole-sequence limit,
uniform at ALL physical times and retaining the actual common Lipschitz
constant. No map limit or time continuity is assumed. The field v is only
used through genuine local error integrability/convergence; no limiting flow,
Euler equation, MP map, inverse identity or ODE is supplied for it here.

The result is an actual continuous quotient-class path on a finite ball.
Selecting/gluing a spatially global joint representative and proving its MP,
inverse and trajectory ODE properties remain separate. Inverse maps do not
inherit the forward temporal Lipschitz bound from this theorem.
-/

noncomputable section
namespace EulerLean.Euler.FlowLocalL1Limit
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem exists_forward_limit {T U R K : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) (hR : 0 < R)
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
    ∃ hX : ∀ (n : ℕ) (t : Icc (0 : ℝ) T), MemLp (Xn n t) 1 (volume.restrict (ball (0 : Plane) R)),
      ∃ Z : C(Icc (0 : ℝ) T,Lp Plane 1 (volume.restrict (ball (0 : Plane) R))),
        (∀ δ > 0, ∀ᶠ n in atTop, ∀ t : Icc (0 : ℝ) T,
          ‖(hX n t).toLp (Xn n t)-Z t‖ < δ) ∧
        LipschitzWith (((volume (ball (0 : Plane) R)).toReal*U).toNNReal) Z := by
  let μ : Measure Plane := volume.restrict (ball (0 : Plane) R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm (n : ℕ) (t : Icc (0 : ℝ) T) : Measurable (Xn n t) :=
    ((hfn n).inverse_at t t.property).measurePreserving.measurable
  have hB : 0 ≤ R+U*T := by positivity
  have hb (n : ℕ) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ, ‖Xn n t x‖ ≤ R+U*T := by
    have hd := IntervalLogarithmicFlowEstimate.displacement_of_spacetime_bound hT hU (hfn n) (hspeed n)
    filter_upwards [hd.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_ball] with x hx hxr
    have hn : ‖Xn n t x‖ ≤ ‖Xn n t x-x‖+‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Xn n t x-x) x
    have hxx : ‖x‖ ≤ R := (mem_ball_zero_iff.mp hxr).le
    have hxt := hx t t.property
    have huT := mul_le_mul_of_nonneg_left t.property.2 hU
    linarith
  have hLip (n : ℕ) (s t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂μ, ‖Xn n s x-Xn n t x‖ ≤ U*dist s t := by
    filter_upwards [(BackwardRegularFlow.trajectories_lipschitz hT hU (hfn n) (hspeed n)).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx
    have h := (lipschitzOnWith_iff_dist_le_mul.mp hx) s s.property t t.property
    change ‖Xn n s x-Xn n t x‖ ≤ U*dist (s:ℝ) (t:ℝ)
    simpa only [dist_eq_norm,Real.coe_toNNReal _ hU] using h
  have hc : ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t : Icc (0 : ℝ) T,
      μ {x | ε < ‖Xn n t x-Xn m t x‖} < ENNReal.ofReal η := by
    intro ε hε η hη
    obtain ⟨N,hN⟩ := FlowCauchyInMeasure.uniform_cauchy_of_local_convergence hT hU hfn hq
      hum hJm hweak hJq hJNI hJB hspeed hlocal herror ε hε η hη
    exact ⟨N,fun n hn m hm t ↦ (hN n hn m hm t t.property).1⟩
  obtain ⟨Z,hZ,hZLip⟩ := BoundedMapCauchy.exists_continuous_l1_limit hB hm hb hU hLip hc
  refine ⟨fun n t ↦ BoundedMapCauchy.memLp_one hm hb n t,Z,hZ,?_⟩
  simpa only [μ,Measure.restrict_apply_univ] using hZLip

end EulerLean.Euler.FlowLocalL1Limit
