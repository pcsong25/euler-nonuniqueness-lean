import EulerLean.Patch.SeparatedMovingBallTube
import EulerLean.Patch.OffSourceHessianContinuity
import EulerLean.Patch.CanonicalOffSourceGradientC1
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Imported.LeanPDE.PartialRegularity

/-!
# Actual joint C1 canonical gradient on a separated moving receiver ball

Source PDF pp.30--32, the companion-field prerequisite of (4.5).
ONE compact active pair tube is DERIVED from the two actual continuous
centers, current source carrier and strict r+s<ell center separation.
Original transport FTC and genuine joint rate/Hessian continuity prove
the actual time and space partials before the primary partial calculus
proves the ORIGINAL full Jacobian and joint C1. The original total and
tag share the SAME canonical RLF. No tube, jet, rate-continuity, spatial
Hessian-continuity, velocity-continuity or material budget is an input.
Only interior receiving-center C1 is used; no centroid ODE is asserted.
-/

noncomputable section
namespace EulerLean.Patch.MovingBallCanonicalGradientC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def gradient (a : ℝ → Plane) (μ : ℝ → Plane → ℝ) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (canonicalVelocity (μ p.1)) (a p.1+p.2)

def rate (a : ℝ → Plane) (μ Ω : ℝ → Plane → ℝ) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  ∫ y : Plane, ExteriorMaterialRate.materialDensity (μ p.1)
    (a p.1+p.2) (deriv a p.1) (canonicalVelocity (Ω p.1)) y

theorem gradient_c1 {T r s ell : ℝ} (hT : 0 < T) (hmargin : r+s < ell)
    {a b : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T)
    (ha1 : ContDiffOn ℝ 1 a (Ioo 0 T)) (hb : ContinuousOn b (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖a t-b t‖)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (b t) s → μ t y=0) :
    ContinuousOn (rate a μ Ω) (Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r) ∧
      ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1)))
        (a p.1+p.2)) (Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r) ∧
      (∀ p ∈ Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r,
        HasFDerivAt (gradient a μ)
          ((ContinuousLinearMap.toSpanSingleton ℝ (rate a μ Ω p)).comp
              (ContinuousLinearMap.fst ℝ ℝ Plane) +
            (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1))) (a p.1+p.2)).comp
              (ContinuousLinearMap.snd ℝ ℝ Plane)) p) ∧
      ContDiffOn ℝ 1 (gradient a μ) (Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r) := by
  let U : Set (ℝ × Plane) := Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) (r)
  have hac : ContinuousOn a (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using ha.continuousOn
  obtain ⟨K,hK,hgap,_,hTube⟩ := SeparatedMovingBallTube.exists_compact_active_tube
    hmargin hac hb hsep hcarrier
  have hm (p : U) : MemLp (μ p.1.1) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr
      (memLp_one_iff_integrable.mpr hμ₀) p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩).1
  have htc : Continuous (fun p : U => (⟨p.1.1,⟨p.2.1.1.le,p.2.1.2.le⟩⟩ : Icc (0 : ℝ) T)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hmc : Continuous (fun p : U => (hm p).toLp (μ p.1.1)) :=
    (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr
      (memLp_one_iff_integrable.mpr hμ₀)).comp htc
  have haCenter : Continuous (fun p : U => a p.1.1) :=
    ha1.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1)
  have hadp : Continuous (fun p : U => deriv a p.1.1) :=
    (ha1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1)
  have hap : Continuous (fun p : U => a p.1.1+p.1.2) :=
    haCenter.add (continuous_snd.comp continuous_subtype_val)
  have hu0 := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have hu : ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (Ω p.1) p.2) (Icc (0 : ℝ) T ×ˢ univ) := by
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    simpa only [he] using hu0.1
  have hup : Continuous (fun p : U × Plane => canonicalVelocity (Ω p.1.1.1) p.2) :=
    hu.comp_continuous
      (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨⟨p.1.2.1.1.le,p.1.2.1.2.le⟩,mem_univ _⟩)
  have hh := OffSourceMaterialContinuity.continuous_material_rate hK hgap
    (fun p : U => μ p.1.1) hm hmc
    (fun p => a p.1.1+p.1.2) (fun p => deriv a p.1.1)
    hap hadp (fun p => canonicalVelocity (Ω p.1.1)) hup
    (fun p => hTube p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩ p.1.2 (Metric.ball_subset_closedBall p.2.2))
  have hRate : ContinuousOn (rate a μ Ω) U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.2
  have hTime : ∀ p ∈ U,
      HasDerivAt (fun t => gradient a μ (t,p.2)) (rate a μ Ω p) p.1 := by
    intro p hp
    have hClosed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
      hTube t ht p.2 (Metric.ball_subset_closedBall hp.2)
    have hConst (z : Plane) : AbsolutelyContinuousOnInterval (fun _ : ℝ => z) 0 T :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => z)).contDiffOn.absolutelyContinuousOnInterval
    have ha : AbsolutelyContinuousOnInterval (fun t => a t+p.2) 0 T := by
      convert! ha.add (hConst p.2) using 1
    have ha1 : ContDiffOn ℝ 1 (fun t => a t+p.2) (Ioo 0 T) :=
      ha1.add contDiffOn_const
    have hC := CanonicalOffSourceGradientC1.gradient_c1 hT hK hgap
      ha ha1
      hflow hΩtr hΩ1 hΩTop htr hμ₀ hc hμ hClosed
    have hd := hC.2.1 p.1 hp.1
    simpa only [gradient,rate,OffSourceGradientOperatorTransport.materialRate,deriv_add_const] using hd
  have hHess := OffSourceHessianContinuity.continuous_hessian hK hgap
    (fun p : U => μ p.1.1) hm hmc
    (fun p => a p.1.1+p.1.2) hap
    (fun p => hTube p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩ p.1.2 (Metric.ball_subset_closedBall p.2.2))
  let H (p : ℝ × Plane) := fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1)))
    (a p.1+p.2)
  have hH : ContinuousOn H U := continuousOn_iff_continuous_domRestrict.mpr hHess.2.2
  have hSpace (p : ℝ × Plane) (hp : p ∈ U) :
      HasFDerivAt (fun z => gradient a μ (p.1,z)) (H p) p.2 := by
    have hd := (hHess.2.1 ⟨p,hp⟩).differentiableAt.hasFDerivAt
    have ht : HasFDerivAt (fun z : Plane => a p.1+z)
        (ContinuousLinearMap.id ℝ Plane) p.2 :=
      (hasFDerivAt_id p.2).const_add (a p.1)
    simpa only [gradient,Function.comp_def,ContinuousLinearMap.comp_id] using hd.comp p.2 ht
  have hD1 : ContinuousOn (fun p => ContinuousLinearMap.toSpanSingleton ℝ (rate a μ Ω p)) U :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ (Plane →L[ℝ] Plane)).continuous.comp_continuousOn hRate
  have hTimeFD (p : ℝ × Plane) (hp : p ∈ U) :
      HasFDerivAt (fun t => gradient a μ (t,p.2))
        (ContinuousLinearMap.toSpanSingleton ℝ (rate a μ Ω p)) p.1 := (hTime p hp).hasFDerivAt
  exact ⟨hRate,hH,
    fun p hp => PDE.Analysis.hasFDerivAt_of_partial_derivatives (isOpen_Ioo.prod Metric.isOpen_ball)
      hD1 hH hTimeFD hSpace hp,
    PDE.Analysis.contDiffOn_one_of_partial_derivatives (isOpen_Ioo.prod Metric.isOpen_ball)
      hD1 hH hTimeFD hSpace⟩

end EulerLean.Patch.MovingBallCanonicalGradientC1
