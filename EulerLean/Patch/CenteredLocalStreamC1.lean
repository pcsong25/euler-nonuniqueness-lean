import EulerLean.Patch.CenteredVelocityC1
import EulerLean.Patch.CompactScalarRegularity
import EulerLean.Euler.ParametricStreamFunction
import EulerLean.Patch.AdaptedRadius

/-!
# The actual centered radial stream without a time derivative at the base

Actual segment integrability precedes subtraction of the constant velocity.
A local compact scalar extension and existing compact-parametric C1
integration prove regularity of the SAME radial primitive. Spatial
Poincare identifies the original stream derivative at the fixed base,
so this is exactly the source constant/linear stream remainder.
No time derivative of V(t,b), moving base, endpoint jet, or full joint
smoothness is supplied or concluded. Frozen source consumers are unchanged.
-/
noncomputable section
namespace EulerLean.Patch.CenteredLocalStreamC1
open Set Filter MeasureTheory Euler Euler.LocalStreamFunction
open scoped Topology

/-- Both original tested rows are integrable before the constant field is removed. -/
theorem stream_sub_constant {b x : Plane} {r : ℝ} (hr : 0 < r) {V : Plane → Plane}
    (hV : ContinuousOn V (Metric.ball b r)) (hx : x ∈ Metric.ball b r) :
    IntervalIntegrable (fun a : ℝ => formMap (V (b+a • (x-b))) (x-b)) volume 0 1 ∧
    IntervalIntegrable (fun _ : ℝ => formMap (V b) (x-b)) volume 0 1 ∧
    stream (fun y => V y-V b) b x=stream V b x-formMap (V b) (x-b) := by
  have hI : IntervalIntegrable (fun a : ℝ => formMap (V (b+a • (x-b))) (x-b)) volume 0 1 :=
    intervalIntegrable_radial hr hV hx
  have hC : IntervalIntegrable (fun _ : ℝ => formMap (V b) (x-b)) volume 0 1 := intervalIntegrable_const
  refine ⟨hI,hC,?_⟩
  have hEq (a : ℝ) : formMap (V (b+a • (x-b))-V b) (x-b)=
      formMap (V (b+a • (x-b))) (x-b)-formMap (V b) (x-b) := by
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (x-b)) (formMap.map_sub _ _)
  change (∫ a in (0 : ℝ)..1, formMap (V (b+a • (x-b))-V b) (x-b))=_
  simp_rw [hEq]
  rw [intervalIntegral.integral_sub hI hC,intervalIntegral.integral_const]
  simp only [sub_zero,one_smul]
  rfl

/-- Local C1 velocity suffices for joint C1 of its genuine radial primitive. -/
theorem contDiffOn_stream {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ}
    (hr : 0 < r) {W : ℝ × Plane → Plane}
    (hW : ContDiffOn ℝ 1 W (I ×ˢ Metric.ball b r)) :
    ContDiffOn ℝ 1 (ParametricStreamFunction.stream W b) (I ×ˢ Metric.ball b r) := by
  let mapR : (ℝ × Plane) × ℝ → ℝ × Plane := fun q =>
    (q.1.1,b+q.2 • (q.1.2-b))
  let D := mapR ⁻¹' (I ×ˢ Metric.ball b r)
  have hMap : ContDiff ℝ 1 mapR := by fun_prop
  have hD : IsOpen D := (hI.prod Metric.isOpen_ball).preimage hMap.continuous
  let f := ParametricStreamFunction.radialIntegrand W b
  have hf : ContDiffOn ℝ 1 f D :=
    (formMap.contDiff.comp_contDiffOn (hW.comp hMap.contDiffOn (fun _ h => h))).clm_apply
      (by fun_prop)
  intro p hp
  let K := ({p} : Set (ℝ × Plane)) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hKD : K ⊆ D := by
    rintro ⟨q,a⟩ ⟨hq,ha⟩
    have hqp : q=p := mem_singleton_iff.mp hq
    subst q
    exact ⟨hp.1,radial_segment_mem hr hp.2 ha⟩
  obtain ⟨F,N,hF,_,_,hN,hKN,_,hEq,_⟩ := CompactScalarRegularity.exists_extension hK hD hKD hf
  obtain ⟨δ,hδ,hδN⟩ := hK.exists_thickening_subset_open hN hKN
  have hi := PDE.contDiff_integral_compact_parametrization
    (μ := volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) hF continuous_subtype_val
  have he : (fun q : ℝ × Plane => ∫ a : Icc (0 : ℝ) 1, F (q,(a:ℝ)) ∂(volume.comap Subtype.val))
      =ᶠ[𝓝 p] ParametricStreamFunction.stream W b := by
    filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
    calc
      _ = ∫ a : Icc (0 : ℝ) 1, f (q,(a:ℝ)) ∂(volume.comap Subtype.val) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun a => hEq (hδN (Metric.mem_thickening_iff.mpr
          ⟨(p,(a:ℝ)),⟨mem_singleton _,a.property⟩,by
            change max (dist q p) (dist (a:ℝ) (a:ℝ))<δ
            simpa only [dist_self,max_eq_left (dist_nonneg : 0≤dist q p)] using
              (show dist q p<δ from hq)⟩)))
      _ = _ := ParametricStreamFunction.integral_comap_eq_stream W b q
  exact (hi.contDiffAt.congr_of_eventuallyEq he.symm).contDiffWithinAt

/-- Spatial divergence zero identifies the literal source centered-stream remainder. -/
theorem centered_stream_eq {b x : Plane} {r : ℝ} (hr : 0 < r) {V : Plane → Plane}
    (hV : DifferentiableOn ℝ V (Metric.ball b r))
    (hdiv : ∀ y ∈ Metric.ball b r,LinearMap.trace ℝ Plane (fderiv ℝ V y).toLinearMap=0)
    (hx : x ∈ Metric.ball b r) :
    stream (fun y => V y-V b) b x=AdaptedRadius.centeredStream (stream V b) b (x-b) := by
  have hd : fderiv ℝ (stream V b) b=formMap (V b) :=
    (hasFDerivAt_stream hr
      (fun y hy => (hV.differentiableAt (Metric.isOpen_ball.mem_nhds hy)).hasFDerivAt)
      hdiv (Metric.mem_ball_self hr)).fderiv
  rw [(stream_sub_constant hr hV.continuousOn hx).2.2]
  simp only [AdaptedRadius.centeredStream,add_sub_cancel,stream_center,sub_zero,hd]

/-- The SAME original centered stream is jointly C1 from actual Jacobian C1 only. -/
theorem contDiffOn_centered_stream {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ}
    (hr : 0 < r) {V : ℝ → Plane → Plane}
    (hV : ∀ t ∈ I,DifferentiableOn ℝ (V t) (Metric.ball b r))
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (V p.1) p.2)
      (I ×ˢ Metric.ball b r))
    (hdiv : ∀ t ∈ I,∀ y∈Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (V t) y).toLinearMap=0) :
    ContDiffOn ℝ 1 (fun p : ℝ × Plane =>
      AdaptedRadius.centeredStream (stream (V p.1) b) b (p.2-b)) (I ×ˢ Metric.ball b r) := by
  have hW := CenteredVelocityC1.contDiffOn_centered hI hr hV hG
  have hP := contDiffOn_stream hI hr hW
  apply hP.congr
  intro p hp
  exact (centered_stream_eq hr (hV p.1 hp.1) (hdiv p.1 hp.1) hp.2).symm

end EulerLean.Patch.CenteredLocalStreamC1
