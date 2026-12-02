import EulerLean.Patch.OffSourceMaterialContinuity
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Foundation.ClosedIntervalDerivative

/-!
# Original off-source gradients differentiated within the closed time slab

Source PDF pp.30--32. The SAME original RLF/tag transport gives the
operator FTC and strong L1 density continuity. A continuous observer
velocity with genuine AE interior observer jets yields the literal
original D2K rate, continuous on the CLOSED interval. Its genuine row
integrability precedes the actual operator/temporal identities. Only
after AE observer-jet equality is transferred to the original integrals
does closed-interval calculus give true WITHIN derivatives of both the
gradient moment and the actual canonical spatial derivative.

No original outside-slab derivative, endpoint material Jacobian, assigned
rate continuity, joint temporal infinity, new flow or complete Lemma4.2
is supplied or concluded. The generic observer velocity/AE jets are honest
path inputs; actual centroid-average consumers derive them separately.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OffSourceGradientWithinDerivative
open Set Filter MeasureTheory Euler OffSourceGradientOperatorTransport
open scoped Topology

def rate (a w : ℝ→Plane) (μ : ℝ→Plane→ℝ) (u : ℝ→Plane→Plane) (t:ℝ) : Plane→L[ℝ]Plane :=
  ∫ y:Plane,ExteriorMaterialRate.materialDensity (μ t) (a t) (w t) (u t) y

theorem properties {T:ℝ} (hT:0<T)
    {K:Set (Plane×Plane)} (hK:IsCompact K) (hgap:K⊆OffSourceGradientTransport.offDiagonal)
    {a:ℝ→Plane} (ha:AbsolutelyContinuousOnInterval a 0 T)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htr:Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀:Integrable μ₀ volume) (hc:HasCompactSupport μ₀)
    (hμ:AEStronglyMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hu:ContinuousOn (Function.uncurry u) (Icc (0:ℝ) T ×ˢ univ))
    {U:ℝ} (hU:0≤U) (hspeed:∀ t∈Icc (0:ℝ) T,∀ y:Plane,‖u t y‖≤U)
    (w:ℝ→Plane) (hw:ContinuousOn w (Icc 0 T))
    (hwa:∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt a (w t) t)
    (hTube:∀ t∈Icc (0:ℝ) T,∀ᵐ y ∂(volume:Measure Plane),μ t y≠0 → (a t,y)∈K) :
    ContinuousOn (rate a w μ u) (Icc 0 T) ∧
      Integrable (rate a w μ u) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t∈Icc (0:ℝ) T,gradientMoment a μ t=gradientMoment a μ 0+∫ s in 0..t,rate a w μ u s) ∧
      ∀ t∈Icc (0:ℝ) T,
        Integrable (fun y:Plane=>μ t y • fderiv ℝ kernel (a t-y)) volume ∧
        Integrable (ExteriorMaterialRate.materialDensity (μ t) (a t) (w t) (u t)) volume ∧
        gradientMoment a μ t=fderiv ℝ (canonicalVelocity (μ t)) (a t) ∧
        HasDerivWithinAt (gradientMoment a μ) (rate a w μ u t) (Icc 0 T) t ∧
        HasDerivWithinAt (fun s=>fderiv ℝ (canonicalVelocity (μ s)) (a s))
          (rate a w μ u t) (Icc 0 T) t ∧
        derivWithin (fun s=>fderiv ℝ (canonicalVelocity (μ s)) (a s)) (Icc 0 T) t=rate a w μ u t := by
  have hInitial:MemLp μ₀ 1 volume:=memLp_one_iff_integrable.mpr hμ₀
  have hm (t:Icc (0:ℝ) T):MemLp (μ t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr hInitial t t.property).1
  have hmc:Continuous (fun t:Icc (0:ℝ) T=>(hm t).toLp (μ t)):=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr hInitial
  have hac:Continuous (fun t:Icc (0:ℝ) T=>a t):=
    continuousOn_iff_continuous_domRestrict.mp (ha.continuousOn.mono Icc_subset_uIcc)
  have hwc:Continuous (fun t:Icc (0:ℝ) T=>w t):=
    continuousOn_iff_continuous_domRestrict.mp hw
  have huc:Continuous (fun p:Icc (0:ℝ) T×Plane=>u p.1 p.2):=
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p=>⟨p.1.property,mem_univ _⟩)
  have hMaterial:=OffSourceMaterialContinuity.continuous_material_rate hK hgap
    (fun t:Icc (0:ℝ) T=>μ t) hm hmc (fun t=>a t) (fun t=>w t) hac hwc
    (fun t=>u t) huc (fun t=>hTube t t.property)
  have hRc:ContinuousOn (rate a w μ u) (Icc 0 T):=
    continuousOn_iff_continuous_domRestrict.mpr hMaterial.2
  have huAE:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hFTC:=operator_transport hT hK hgap ha hflow htr hμ₀ hc hμ huAE hU hspeed hTube
  have hD:deriv a=ᵐ[((volume:Measure ℝ).restrict (Icc 0 T))] w:=by
    have hh:=hwa.mono (fun t ht=>ht.deriv)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hEqRate:materialRate a μ u=ᵐ[((volume:Measure ℝ).restrict (Icc 0 T))] rate a w μ u:=
    hD.mono (fun t ht=>by simp only [materialRate,rate,ht])
  have hIntegral (t:ℝ) (ht:t∈Icc (0:ℝ) T) :
      (∫ s in 0..t,materialRate a μ u s)=∫ s in 0..t,rate a w μ u s:=by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
      ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (hEqRate.filter_mono (ae_mono
      (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
  have hEq (t:ℝ) (ht:t∈Icc (0:ℝ) T) :
      gradientMoment a μ t=gradientMoment a μ 0+∫ s in 0..t,rate a w μ u s:=by
    rw [←hIntegral t ht]
    exact hFTC.2.2.2.2.2 t ht
  have hWithin:=ClosedIntervalDerivative.of_integral_eq hT.le hRc hEq
  obtain ⟨d,hd,hKd⟩:=OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
  have hSpatial (t:ℝ) (ht:t∈Icc (0:ℝ) T) :
      gradientMoment a μ t=fderiv ℝ (canonicalVelocity (μ t)) (a t):=
    gradientMoment_eq_fderiv (memLp_one_iff_integrable.mp (hm ⟨t,ht⟩)) hd
      ((hTube t ht).mono fun y hy hn=>hKd (a t,y) (hy hn))
  refine ⟨hRc,hRc.integrableOn_compact isCompact_Icc,hEq,?_⟩
  intro t ht
  have hActual:= (hWithin t ht).congr_of_mem (fun s hs=>(hSpatial s hs).symm) ht
  exact ⟨hFTC.1 t ht,hMaterial.1 ⟨t,ht⟩,hSpatial t ht,hWithin t ht,hActual,
    hActual.derivWithin (uniqueDiffOn_Icc hT t ht)⟩

end EulerLean.Patch.OffSourceGradientWithinDerivative
