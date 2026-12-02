import EulerLean.Patch.LocalStreamSpatialContinuity

/-!
# The actual moving-base radial stream with continuous time dependence

A continuous center suffices: translation to a fixed zero-centered ball
identifies the ORIGINAL radial integral and reuses its proved parameter
continuity. At each fixed time the actual base is constant before spatial
differentiation. Spatial Poincare therefore identifies the genuine stream
gradient and Hessian, yielding their continuity and exact velocity recovery.

This is the local spatial ingredient for source PDF p.86's compact exterior
stream matching. No time derivative of the center, velocity, or stream is
assumed or concluded, and no extension or prescribed stream is an input.
-/

noncomputable section
namespace EulerLean.Patch.MovingRadialStreamC0
open Set Filter MeasureTheory Euler Euler.LocalStreamFunction
open scoped Topology

def stream (V : ℝ × Plane → Plane) (b : ℝ → Plane) (p : ℝ × Plane) : ℝ :=
  ParametricStreamFunction.stream V (b p.1) p

theorem continuousOn_stream {b : ℝ → Plane} (hb : Continuous b) {r : ℝ} (hr : 0 < r)
    {V : ℝ × Plane → Plane}
    (hV : ContinuousOn V {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r}) :
    ContinuousOn (stream V b) {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r} := by
  let W (p : ℝ × Plane) := V (p.1,b p.1+p.2)
  have hMap : Continuous (fun p : ℝ × Plane => (p.1,b p.1+p.2)) :=
    continuous_fst.prodMk ((hb.comp continuous_fst).add continuous_snd)
  have hW : ContinuousOn W ((univ : Set ℝ) ×ˢ Metric.ball (0 : Plane) r) := by
    apply hV.comp hMap.continuousOn
    intro p hp
    change b p.1+p.2 ∈ Metric.ball (b p.1) r
    simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hp.2
  have hS := LocalStreamSpatialContinuity.continuousOn_stream isOpen_univ hr hW
  have hInv : Continuous (fun p : ℝ × Plane => (p.1,p.2-b p.1)) :=
    continuous_fst.prodMk (continuous_snd.sub (hb.comp continuous_fst))
  have hc : ContinuousOn (fun p : ℝ × Plane =>
      ParametricStreamFunction.stream W 0 (p.1,p.2-b p.1))
      {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r} := by
    apply hS.comp hInv.continuousOn
    intro p hp
    refine ⟨mem_univ _,?_⟩
    change p.2 ∈ Metric.ball (b p.1) r at hp
    simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hp
  apply hc.congr
  intro p _
  simp only [stream,ParametricStreamFunction.stream,LocalStreamFunction.stream,W,zero_add,sub_zero]

theorem properties {b : ℝ → Plane} (hb : Continuous b) {r : ℝ} (hr : 0 < r)
    {V : ℝ × Plane → Plane}
    (hC : ContinuousOn V {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r})
    (hSlice : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball (b t) r))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => V (p.1,x)) p.2)
      {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r})
    (hdiv : ∀ p : ℝ × Plane, p.2 ∈ Metric.ball (b p.1) r →
      LinearMap.trace ℝ Plane (fderiv ℝ (fun x => V (p.1,x)) p.2).toLinearMap=0) :
    ContinuousOn (stream V b) {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r} ∧
      (∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => stream V b (t,x)) (Metric.ball (b t) r)) ∧
      ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => stream V b (p.1,x)) p.2)
        {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r} ∧
      ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => stream V b (p.1,x))) p.2)
        {p : ℝ × Plane | p.2 ∈ Metric.ball (b p.1) r} ∧
      ∀ p : ℝ × Plane, p.2 ∈ Metric.ball (b p.1) r →
        StreamTestDerivatives.streamTest (stream V b) p=V p := by
  have hD (t : ℝ) (x : Plane) (hx : x ∈ Metric.ball (b t) r) :
      HasFDerivAt (fun y => V (t,y)) (fderiv ℝ (fun y => V (t,y)) x) x :=
    ((hSlice t).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hP (p : ℝ × Plane) (hp : p.2 ∈ Metric.ball (b p.1) r) :
      fderiv ℝ (fun x => stream V b (p.1,x)) p.2=formMap (V p) ∧
      fderiv ℝ (fderiv ℝ (fun x => stream V b (p.1,x))) p.2=
        formMap.comp (fderiv ℝ (fun x => V (p.1,x)) p.2) ∧
      StreamTestDerivatives.streamTest (stream V b) p=V p := by
    simp only [stream,ParametricStreamFunction.stream,StreamTestDerivatives.streamTest]
    exact ⟨(hasFDerivAt_stream hr (hD p.1) (fun x hx => hdiv (p.1,x) hx) hp).fderiv,
      (hasFDerivAt_fderiv_stream hr (hD p.1) (fun x hx => hdiv (p.1,x) hx) hp).fderiv,
      perp_gradient_stream hr (hD p.1) (fun x hx => hdiv (p.1,x) hx) hp⟩
  refine ⟨continuousOn_stream hb hr hC,?_,?_,?_,fun p hp => (hP p hp).2.2⟩
  · intro t
    simp only [stream,ParametricStreamFunction.stream]
    exact LocalStreamFunction.contDiffOn_stream hr (hSlice t) (fun x hx => hdiv (t,x) hx)
  · exact (formMap.continuous.comp_continuousOn hC).congr (fun p hp => (hP p hp).1)
  · exact (continuousOn_const.clm_comp hG).congr (fun p hp => (hP p hp).2.1)

end EulerLean.Patch.MovingRadialStreamC0
