import EulerLean.Patch.SourceCentroidRateScaling
import EulerLean.Patch.SourceNormalizationExteriorC1
import EulerLean.Patch.SourceNormalizationRegularityC1
import EulerLean.Patch.SourceNormalizationNormsC1
import EulerLean.Patch.CentroidDynamics
import EulerLean.Euler.ActiveTransportTransfer

/-!
# True normalized centroid point-velocity approximation

Source (3.11), (7.1), PDF pp.23--24,33--35,75. SAME original
canonical-total/tag transport and INITIAL probability data give actual
normalized centroid jets and current probabilities. Genuine singular
rows precede the exact normalized canonical split. Honest stopped
support/separation and actual physical spatial smoothness then give
the original internal/exterior averaging estimates with ACTUAL variances.
The Hessian coefficient is the literal whole-union norm, derived finite
before toReal and identified with tau*d times its physical counterpart.
No Pe, centroid ODE/error, variance bound, current norm, numerical source
budget, future carrier or endpoint time jet is assumed or asserted.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizedCentroidErrorC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bound_at {T d Γ τ S : ℝ} (hT : 0 < T) (hd : 0 < d) (hΓ : 0 < Γ)
    (hτ : τ=d^2/Γ) (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (ε : ι → ℝ) (hε : ∀ j, |ε j|=1)
    (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htr : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀ j, MemLp (μ₀ j) 1 volume) (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (hmass : ∀ j, (∫ x : Plane, μ₀ j x)=1) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) S) {r ell : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell/8)
    (hsupp : ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.ball (centroid (fun z => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ z))) s) r →
        CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s)) y=0)
    (hsep : ∀ i j, j ≠ i → ell ≤
      ‖centroid (fun z => CanonicalSpatialRescaling.density d 1 (μ i (time tin τ z))) s-
        centroid (fun z => CanonicalSpatialRescaling.density d 1 (μ j (time tin τ z))) s‖)
    {U : Set Plane} (hU : IsOpen U)
    (hSlice : ContDiffOn ℝ (⊤ : ℕ∞)
      (ClusterVarianceDynamics.exteriorField (fun j => Γ*ε j) μ (fun t => canonicalVelocity (Ω t))
        (time tin τ s)) U)
    (hTube : ∀ j x, x ∈ Metric.closedBall (centers μ j (time tin τ s)) (d*(2*r)) → x ∈ U) :
    let ν := SourceNormalizationExteriorC1.components tin τ d μ
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vp := ClusterVarianceDynamics.exteriorField (fun j => Γ*ε j) μ (fun t => canonicalVelocity (Ω t))
    let Vn := velocity tin τ d Vp
    (∀ y, ClusterVarianceDynamics.exteriorField ε ν un s y=Vn s y) ∧
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s=
        (τ*d)*SourceExteriorNormIdentification.hessianNorm (d*(2*r)) (centers μ) Vp (time tin τ s) ∧
      ∀ i,
        Integrable (fun y : Plane => ν i s y • un s y) volume ∧
        HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s ∧
        ‖deriv (centroid (ν i)) s-PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i‖ ≤
          (256*(Fintype.card ι : ℝ)/ell^3)*(∑ j, CorrectedEnergyStatic.variance (ν j s))+
            SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s*
              CorrectedEnergyStatic.variance (ν i s) := by
  dsimp only
  let u := fun t => canonicalVelocity (Ω t)
  let ν := SourceNormalizationExteriorC1.components tin τ d μ
  let un := velocity tin τ d u
  let Vp := ClusterVarianceDynamics.exteriorField (fun j => Γ*ε j) μ u
  let Vn := velocity tin τ d Vp
  have hτp : 0 < τ := by rw [hτ]; positivity
  have hsC := Ioo_subset_Icc_self hs
  have ht : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτp.le hsC.1),
      by linarith only [mul_le_mul_of_nonneg_left hsC.2 hτp.le,hEnd]⟩
  have hp (j : ι) := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
    (htr j _ ht) (memLp_one_iff_integrable.mp (h1 j)) (hpos j)
  have hC1 (j : ι) := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (h1 j) _ ht).1
  have hCT (j : ι) := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (hTop j) _ ht).1
  have hN1 (j : ι) : MemLp (ν j s) 1 volume := SpatialLpScaling.memLp_density hd 1 (hC1 j)
  have hNT (j : ι) : MemLp (ν j s) ⊤ volume := SpatialLpScaling.memLp_density hd 1 (hCT j)
  have hNpos (j : ι) : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν j s y := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae (hp j).2.1]
      with y hy
    exact mul_nonneg (by positivity : 0 ≤ d^2/1) hy
  have hNm (j : ι) : (∫ y : Plane, ν j s y)=1 := by
    change (∫ y : Plane, CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s)) y)=1
    simpa only [inv_one,one_mul,(hp j).2.2,hmass j] using
      (CanonicalSpatialRescaling.integral_density hd 1 (hp j).1).2
  have hCenters (j : ι) : centers ν j s=SourceNormalizationJetsC1.centers tin τ d (centers μ) j s :=
    ((SourceNormalizedCentroidC1.source_data hT hd hτp hS htin hEnd hflow hΩtr hΩ1 hΩTop
      (htr j) (h1 j) (hTop j) (hc j) (hμ j)).2.2.1 s hsC).2.2
  have hExt (y : Plane) : ClusterVarianceDynamics.exteriorField ε ν un s y=Vn s y :=
    (SourceNormalizationExteriorC1.transported_exteriorField hd hΓ hτ tin ε hflow htr h1 hTop s ht y).2.2
  have hNorm := SourceNormalizationNormsC1.spatial_norms hd hΓ hτ (by positivity : 0 < 2*r)
    tin s (centers μ) Vp hU hSlice hTube
  have hHN : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s=
      (τ*d)*SourceExteriorNormIdentification.hessianNorm (d*(2*r)) (centers μ) Vp (time tin τ s) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh⟩ := hNorm
    simpa only [SourceExteriorNormIdentification.hessianNorm,SourceExteriorNormIdentification.neighborhood,hCenters] using hh
  let Un := (fun y : Plane => d • y) ⁻¹' U
  have hUn : IsOpen Un := hU.preimage (continuous_const_smul d)
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Vn s) Un :=
    SourceNormalizationRegularityC1.spatially_smooth tin τ d s hSlice
  have hTubeN (j : ι) (y : Plane) (hy : y ∈ Metric.closedBall (centers ν j s) (2*r)) : y ∈ Un := by
    have hb : d • centers ν j s=centers μ j (time tin τ s) := by
      rw [hCenters]
      simp only [SourceNormalizationJetsC1.centers,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    apply hTube j (d • y)
    rw [←hb,Metric.mem_closedBall,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy) hd.le
  have hG := (contDiffOn_infty_iff_fderiv_of_isOpen hUn).mp hSmooth
  have hH := (contDiffOn_infty_iff_fderiv_of_isOpen hUn).mp hG.2
  have hFields (j : ι) : ContinuousOn (fderiv ℝ (fderiv ℝ (Vn s))) (Metric.closedBall (centers ν j s) (2*r)) :=
    hH.2.continuousOn.mono (hTubeN j)
  have hCap (j : ι) (y : Plane) (hy : y ∈ Metric.closedBall (centers ν j s) (2*r)) :
      ‖fderiv ℝ (fderiv ℝ (Vn s)) y‖ ≤ SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s := by
    change _ ≤ (eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤
      ((volume : Measure Plane).restrict (⋃ j,Metric.ball (centers ν j s) (2*r)))).toReal
    rw [CompactBallEssentialNorm.toReal_eLpNorm_top_iUnion_balls_eq
      (E := Plane →L[ℝ] (Plane →L[ℝ] Plane)) (b := fun j => centers ν j s)
      (f := fderiv ℝ (fderiv ℝ (Vn s))) (by positivity : 0 < 2*r) hFields]
    exact_mod_cast (CompactBallEssentialNorm.nnnorm_le_closedBallNorm (hFields j) hy).trans
      (Finset.le_sup (f := fun j => CompactBallEssentialNorm.closedBallNorm (centers ν j s) (2*r)
        (fderiv ℝ (fderiv ℝ (Vn s)))) (Finset.mem_univ j))
  have hField := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le (fun _ => (1 : ℝ))
    (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ => Ω)=Ω := by
    funext t y
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hField
  obtain ⟨huc,U0,hU0,_,_,_,_,_,hSpeed,_⟩ := hField
  have huC : Continuous (u (time tin τ s)) :=
    huc.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨ht,mem_univ y⟩)
  have huN : AEStronglyMeasurable (un s) volume :=
    ((huC.comp (continuous_const_smul d)).const_smul (τ/d)).aestronglyMeasurable
  have hSpeedN (y : Plane) : ‖un s y‖ ≤ (τ/d)*U0 := by
    change ‖(τ/d) • u (time tin τ s) (d • y)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (div_pos hτp hd).le]
    exact mul_le_mul_of_nonneg_left (hSpeed _ ht (d • y)) (div_pos hτp hd).le
  have hfield (y : Plane) : un s y=canonicalVelocity (ClusterEnergy.vorticity ε (fun j => ν j s)) y+Vn s y := by
    rw [←hExt y]
    dsimp only [ClusterVarianceDynamics.exteriorField,ClusterVarianceDynamics.clusterVorticity]
    abel
  refine ⟨hExt,hHN,?_⟩
  intro i
  have hData := SourceCentroidRateScaling.source_data hT hd hτp hS htin hEnd hflow hΩtr hΩ1 hΩTop
    (htr i) (h1 i) (hTop i) (hc i) (hμ i)
  have hD : HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s := hData.2.2.2 s hs
  have hsrc := CentroidDynamics.sourceRate_eq_centroidRate ε ν un Vn hN1 hNT hNm huN hSpeedN hfield i
  have hi := CentroidAveragingError.internal_centroid_error ε (fun j => ν j s) i hε hN1 hNT hNpos hNm
    hr hell hrl hsupp (hsep i)
  have hiEq : (∫ y : Plane, ν i s y • CentroidAveragingError.internalField ε (fun j => ν j s) i y)-
      CentroidAveragingError.pointField ε (fun j => ν j s) i=CentroidDynamics.internalError ε ν i s := by
    rw [hi.2.1]
    simp only [CentroidDynamics.internalError,ClusterImpulse.internalError,CentroidAveragingError.pointField,
      smul_sub,Finset.sum_sub_distrib]
  have hV2 (y : Plane) (hy : ‖y-centers ν i s‖ < 2*r) : ContDiffAt ℝ 2 (Vn s) y :=
    (hSmooth.contDiffAt (hUn.mem_nhds (hTubeN i y (Metric.mem_closedBall.mpr (by
      simpa only [dist_eq_norm] using hy.le))))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hext := CentroidAveragingError.exterior_centroid_error hr (hNT i) (hNpos i) (hNm i)
    (hsupp i) hV2 (fun y hy => hCap i y (by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact hy.le))
  refine ⟨hsrc.1,hD,?_⟩
  have heq : deriv (centroid (ν i)) s-PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i=
      CentroidDynamics.internalError ε ν i s+CentroidDynamics.exteriorError (ν i) Vn s := by
    rw [hD.deriv,←hsrc.2.2.2,CentroidDynamics.sourceRate]
    have hpoint : CentroidDynamics.pointVelocity ε ν Vn i s=
        PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i := rfl
    rw [hpoint]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (by rw [←hiEq]; exact hi.2.2.2) hext.2)

end EulerLean.Patch.SourceNormalizedCentroidErrorC1
