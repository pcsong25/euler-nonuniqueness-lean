import EulerLean.Patch.StoppedHierarchyOffsetTube
import EulerLean.Patch.OffSourceHessianContinuity
import EulerLean.Patch.CanonicalOffSourceGradientC1
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Imported.LeanPDE.PartialRegularity

/-!
# Actual joint C1 canonical gradients in the stopped moving frame

Source PDF pages 30--32. The same original canonical RLF transports total
vorticity and the tag. Bounded initial total data derive actual joint
velocity continuity; actual tag transport derives its strong L1 classes.
Current stopped carriers and the AC reference construct ONE compact active
pair tube for ALL closed offsets and closed times before any cutoff.

True weighted row integrability gives JOINT continuity of the original
D2K material rate and actual spatial Hessian. The actual fixed-offset time
partial follows from original FTC at EVERY interior time; the actual space
partial follows from genuine off-source differentiation. The EXISTING
primary partial-derivative theorem then proves the full joint derivative
and joint C1 of the ORIGINAL canonical spatial gradient on the open moving
frame product. No continuity of a density representative, supplied tube,
velocity continuity, rate/Hessian continuity, joint jet or PDE derivative
is an input. No endpoint reference jet or higher time regularity is claimed.
-/

noncomputable section
namespace EulerLean.Patch.MovingFrameCanonicalGradientC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def gradient (L : ℝ) (n : ℕ) (Z : ℝ → Plane) (μ : ℝ → Plane → ℝ) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (canonicalVelocity (μ p.1)) (Z p.1+(Scales.R L n : Plane)+p.2)

def rate (L : ℝ) (n : ℕ) (Z : ℝ → Plane) (μ Ω : ℝ → Plane → ℝ) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  ∫ y : Plane, ExteriorMaterialRate.materialDensity (μ p.1)
    (Z p.1+(Scales.R L n : Plane)+p.2) (deriv Z p.1) (canonicalVelocity (Ω p.1)) y

theorem gradient_c1 {T L δ : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) {n k : ℕ} (hnk : n ≠ k)
    {Z : ℝ → Plane} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ t y=0) :
    ContinuousOn (rate L n Z μ Ω) (Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) (2*δ*Scales.R L n)) ∧
      ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1)))
        (Z p.1+(Scales.R L n : Plane)+p.2))
        (Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) (2*δ*Scales.R L n)) ∧
      (∀ p ∈ Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) (2*δ*Scales.R L n),
        HasFDerivAt (gradient L n Z μ)
          ((ContinuousLinearMap.toSpanSingleton ℝ (rate L n Z μ Ω p)).comp
              (ContinuousLinearMap.fst ℝ ℝ Plane) +
            (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1)))
              (Z p.1+(Scales.R L n : Plane)+p.2)).comp
              (ContinuousLinearMap.snd ℝ ℝ Plane)) p) ∧
      ContDiffOn ℝ 1 (gradient L n Z μ)
        (Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) (2*δ*Scales.R L n)) := by
  let U : Set (ℝ × Plane) := Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) (2*δ*Scales.R L n)
  have hZc : ContinuousOn Z (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hZ.continuousOn
  obtain ⟨K,hK,hgap,hTube⟩ := StoppedHierarchyOffsetTube.exists_compact_offset_tube
    hL hδ hδmax hnk hZc hcarrier
  have hm (p : U) : MemLp (μ p.1.1) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr
      (memLp_one_iff_integrable.mpr hμ₀) p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩).1
  have htc : Continuous (fun p : U => (⟨p.1.1,⟨p.2.1.1.le,p.2.1.2.le⟩⟩ : Icc (0 : ℝ) T)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hmc : Continuous (fun p : U => (hm p).toLp (μ p.1.1)) :=
    (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr
      (memLp_one_iff_integrable.mpr hμ₀)).comp htc
  have hZp : Continuous (fun p : U => Z p.1.1) :=
    hZ1.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1)
  have hZdp : Continuous (fun p : U => deriv Z p.1.1) :=
    (hZ1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1)
  have hap : Continuous (fun p : U => Z p.1.1+(Scales.R L n : Plane)+p.1.2) :=
    (hZp.add continuous_const).add (continuous_snd.comp continuous_subtype_val)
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
    (fun p => Z p.1.1+(Scales.R L n : Plane)+p.1.2) (fun p => deriv Z p.1.1)
    hap hZdp (fun p => canonicalVelocity (Ω p.1.1)) hup
    (fun p => hTube p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩ p.1.2 (Metric.ball_subset_closedBall p.2.2))
  have hRate : ContinuousOn (rate L n Z μ Ω) U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.2
  have hTime : ∀ p ∈ U,
      HasDerivAt (fun t => gradient L n Z μ (t,p.2)) (rate L n Z μ Ω p) p.1 := by
    intro p hp
    have hClosed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
      hTube t ht p.2 (Metric.ball_subset_closedBall hp.2)
    have hConst (z : Plane) : AbsolutelyContinuousOnInterval (fun _ : ℝ => z) 0 T :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => z)).contDiffOn.absolutelyContinuousOnInterval
    have ha : AbsolutelyContinuousOnInterval (fun t => Z t+(Scales.R L n : Plane)+p.2) 0 T := by
      convert! (hZ.add (hConst (Scales.R L n : Plane))).add (hConst p.2) using 1
    have ha1 : ContDiffOn ℝ 1 (fun t => Z t+(Scales.R L n : Plane)+p.2) (Ioo 0 T) :=
      (hZ1.add contDiffOn_const).add contDiffOn_const
    have hC := CanonicalOffSourceGradientC1.gradient_c1 hT hK hgap
      ha ha1
      hflow hΩtr hΩ1 hΩTop htr hμ₀ hc hμ hClosed
    have hd := hC.2.1 p.1 hp.1
    simpa only [gradient,rate,OffSourceGradientOperatorTransport.materialRate,deriv_add_const] using hd
  have hHess := OffSourceHessianContinuity.continuous_hessian hK hgap
    (fun p : U => μ p.1.1) hm hmc
    (fun p => Z p.1.1+(Scales.R L n : Plane)+p.1.2) hap
    (fun p => hTube p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩ p.1.2 (Metric.ball_subset_closedBall p.2.2))
  let H (p : ℝ × Plane) := fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1)))
    (Z p.1+(Scales.R L n : Plane)+p.2)
  have hH : ContinuousOn H U := continuousOn_iff_continuous_domRestrict.mpr hHess.2.2
  have hSpace (p : ℝ × Plane) (hp : p ∈ U) :
      HasFDerivAt (fun z => gradient L n Z μ (p.1,z)) (H p) p.2 := by
    have hd := (hHess.2.1 ⟨p,hp⟩).differentiableAt.hasFDerivAt
    have ht : HasFDerivAt (fun z : Plane => Z p.1+(Scales.R L n : Plane)+z)
        (ContinuousLinearMap.id ℝ Plane) p.2 :=
      (hasFDerivAt_id p.2).const_add (Z p.1+(Scales.R L n : Plane))
    simpa only [gradient,Function.comp_def,ContinuousLinearMap.comp_id] using hd.comp p.2 ht
  have hD1 : ContinuousOn (fun p => ContinuousLinearMap.toSpanSingleton ℝ (rate L n Z μ Ω p)) U :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ (Plane →L[ℝ] Plane)).continuous.comp_continuousOn hRate
  have hTimeFD (p : ℝ × Plane) (hp : p ∈ U) :
      HasFDerivAt (fun t => gradient L n Z μ (t,p.2))
        (ContinuousLinearMap.toSpanSingleton ℝ (rate L n Z μ Ω p)) p.1 := (hTime p hp).hasFDerivAt
  exact ⟨hRate,hH,
    fun p hp => PDE.Analysis.hasFDerivAt_of_partial_derivatives (isOpen_Ioo.prod Metric.isOpen_ball)
      hD1 hH hTimeFD hSpace hp,
    PDE.Analysis.contDiffOn_one_of_partial_derivatives (isOpen_Ioo.prod Metric.isOpen_ball)
      hD1 hH hTimeFD hSpace⟩

end EulerLean.Patch.MovingFrameCanonicalGradientC1
