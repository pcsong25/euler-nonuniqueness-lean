import EulerLean.Patch.CenteredLocalStreamC1
import EulerLean.Euler.StreamTestDerivatives

/-!
# The actual radial stream with continuous time dependence

Joint continuity of the given velocity on an open fixed ball proves joint
continuity of its literal radial primitive by actual compact-parameter
integration. Genuine spatial smoothness and divergence zero identify its
spatial derivative, Hessian, and perpendicular gradient. Joint continuity
of the actual velocity and its actual spatial derivative then proves joint
continuity of the actual stream gradient and Hessian.

Only the spatial slices are smooth. No time derivative or extension of the
original velocity, stream, or their spatial derivatives is assumed or
concluded. This supplies the local primitive for an anisotropic version of
source Section 7.1's moving-tube stream construction (PDF pp. 78–79).
-/

noncomputable section
namespace EulerLean.Patch.LocalStreamSpatialContinuity
open Set Filter MeasureTheory Euler Euler.LocalStreamFunction
open scoped Topology

theorem continuousOn_stream {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ}
    (hr : 0 < r) {W : ℝ × Plane → Plane}
    (hW : ContinuousOn W (I ×ˢ Metric.ball b r)) :
    ContinuousOn (ParametricStreamFunction.stream W b) (I ×ˢ Metric.ball b r) := by
  let mapR : (ℝ × Plane) × ℝ → ℝ × Plane := fun q =>
    (q.1.1,b+q.2 • (q.1.2-b))
  let D := mapR ⁻¹' (I ×ˢ Metric.ball b r)
  have hMap : Continuous mapR := by fun_prop
  have hD : IsOpen D := (hI.prod Metric.isOpen_ball).preimage hMap
  let f := ParametricStreamFunction.radialIntegrand W b
  have hf : ContDiffOn ℝ 0 f D := contDiffOn_zero.mpr
    ((formMap.continuous.comp_continuousOn (hW.comp hMap.continuousOn (fun _ h => h))).clm_apply
      (by fun_prop))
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
  exact (hi.continuous.continuousAt.congr he).continuousWithinAt

theorem spatial_properties {I : Set ℝ} {b : Plane} {r : ℝ} (hr : 0 < r)
    {V : ℝ × Plane → Plane}
    (hV : ∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0) :
    (∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ParametricStreamFunction.stream V b (t,x)) (Metric.ball b r)) ∧
      ∀ p ∈ I ×ˢ Metric.ball b r,
        fderiv ℝ (fun x => ParametricStreamFunction.stream V b (p.1,x)) p.2=formMap (V p) ∧
        fderiv ℝ (fderiv ℝ (fun x => ParametricStreamFunction.stream V b (p.1,x))) p.2=
          formMap.comp (fderiv ℝ (fun x => V (p.1,x)) p.2) ∧
        StreamTestDerivatives.streamTest (ParametricStreamFunction.stream V b) p=V p := by
  simp only [ParametricStreamFunction.stream, StreamTestDerivatives.streamTest]
  have hD (t : ℝ) (ht : t ∈ I) (x : Plane) (hx : x ∈ Metric.ball b r) :
      HasFDerivAt (fun y => V (t,y)) (fderiv ℝ (fun y => V (t,y)) x) x :=
    ((hV t ht).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hF (t : ℝ) (ht : t ∈ I) (x : Plane) (hx : x ∈ Metric.ball b r) :=
    hasFDerivAt_stream hr (hD t ht) (hdiv t ht) hx
  refine ⟨?_,?_⟩
  · intro t ht
    exact LocalStreamFunction.contDiffOn_stream hr (hV t ht) (hdiv t ht)
  · intro p hp
    refine ⟨(hF p.1 hp.1 p.2 hp.2).fderiv,?_,?_⟩
    · exact (hasFDerivAt_fderiv_stream hr (hD p.1 hp.1) (hdiv p.1 hp.1) hp.2).fderiv
    · exact perp_gradient_stream hr (hD p.1 hp.1) (hdiv p.1 hp.1) hp.2

theorem continuous_spatial_derivatives {I : Set ℝ} {b : Plane} {r : ℝ} (hr : 0 < r)
    {V : ℝ × Plane → Plane}
    (hV : ∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0)
    (hC : ContinuousOn V (I ×ˢ Metric.ball b r))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => V (p.1,x)) p.2)
      (I ×ˢ Metric.ball b r)) :
    ContinuousOn (fun p : ℝ × Plane =>
      fderiv ℝ (fun x => ParametricStreamFunction.stream V b (p.1,x)) p.2) (I ×ˢ Metric.ball b r) ∧
      ContinuousOn (fun p : ℝ × Plane =>
        fderiv ℝ (fderiv ℝ (fun x => ParametricStreamFunction.stream V b (p.1,x))) p.2)
        (I ×ˢ Metric.ball b r) := by
  have hP := (spatial_properties hr hV hdiv).2
  refine ⟨(formMap.continuous.comp_continuousOn hC).congr (fun p hp => (hP p hp).1),?_⟩
  exact (continuousOn_const.clm_comp hG).congr (fun p hp => (hP p hp).2.1)

end EulerLean.Patch.LocalStreamSpatialContinuity
