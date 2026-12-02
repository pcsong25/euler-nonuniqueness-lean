import EulerLean.Patch.SourceNormalizedCentroidErrorC1
import EulerLean.Patch.SourceOffsetInternalCancellation

/-! Exact signed offset projection from original canonical transport.
No geometric support/separation, spatial Hessian, current variance or desired
centroid jet/decomposition is assumed. All current moments and source rates
are derived before signed internal cancellation; there is no numeric bound. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNormalizedOffsetCancellationC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex.ConfigurationField Vortex.SourceOffsetProjection
open scoped ENNReal Topology

theorem offset_error_at {T d Γ τ S : ℝ} (hT : 0 < T) (hd : 0 < d) (hΓ : 0 < Γ)
    (hτ : τ=d^2/Γ) (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 4 → Plane → ℝ)
    (htr : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀ j, MemLp (μ₀ j) 1 volume) (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (hmass : ∀ j, (∫ x : Plane, μ₀ j x)=1) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) S) :
    let ν := SourceNormalizationExteriorC1.components tin τ d μ
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vp := ClusterVarianceDynamics.exteriorField (fun j => Γ*strength j) μ
      (fun t => canonicalVelocity (Ω t))
    let Vn := velocity tin τ d Vp
    let e := fun i => deriv (centroid (ν i)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
    let ext := fun i => CentroidDynamics.exteriorError (ν i) Vn s
    (∀ y, ClusterVarianceDynamics.exteriorField strength ν un s y=Vn s y) ∧
    (∀ i,
      Integrable (fun x : Plane => μ i (time tin τ s) x • x) volume ∧
      Integrable (fun y : Plane => ν i s y • y) volume ∧
      MemLp (ν i s) 1 volume ∧ MemLp (ν i s) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0≤ν i s y) ∧ (∫ y : Plane, ν i s y)=1 ∧
      Integrable (fun y : Plane => ν i s y • un s y) volume ∧
      Integrable (fun y : Plane => ν i s y • Vn s y) volume ∧
      Integrable (fun y : Plane => ν i s y • (Vn s y-Vn s (centroid (ν i) s))) volume ∧
      HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s ∧
      e i=CentroidDynamics.internalError strength ν i s+ext i) ∧
    Loff e=Loff ext := by
  dsimp only
  let u := fun t => canonicalVelocity (Ω t)
  let ν := SourceNormalizationExteriorC1.components tin τ d μ
  let un := velocity tin τ d u
  let Vp := ClusterVarianceDynamics.exteriorField (fun j => Γ*strength j) μ u
  let Vn := velocity tin τ d Vp
  have hτp : 0 < τ := by rw [hτ]; positivity
  have hsC := Ioo_subset_Icc_self hs
  have ht : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτp.le hsC.1),
      by linarith only [mul_le_mul_of_nonneg_left hsC.2 hτp.le,hEnd]⟩
  have hp (j : Fin 4) := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
    (htr j _ ht) (memLp_one_iff_integrable.mp (h1 j)) (hpos j)
  have hC1 (j : Fin 4) := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (h1 j) _ ht).1
  have hCT (j : Fin 4) := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (hTop j) _ ht).1
  have hN1 (j : Fin 4) : MemLp (ν j s) 1 volume := SpatialLpScaling.memLp_density hd 1 (hC1 j)
  have hNT (j : Fin 4) : MemLp (ν j s) ⊤ volume := SpatialLpScaling.memLp_density hd 1 (hCT j)
  have hNpos (j : Fin 4) : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν j s y := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae (hp j).2.1]
      with y hy
    exact mul_nonneg (by positivity : 0 ≤ d^2/1) hy
  have hNm (j : Fin 4) : (∫ y : Plane, ν j s y)=1 := by
    change (∫ y : Plane, CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s)) y)=1
    simpa only [inv_one,one_mul,(hp j).2.2,hmass j] using
      (CanonicalSpatialRescaling.integral_density hd 1 (hp j).1).2
  have hExt (y : Plane) : ClusterVarianceDynamics.exteriorField strength ν un s y=Vn s y :=
    (SourceNormalizationExteriorC1.transported_exteriorField hd hΓ hτ tin strength hflow htr h1 hTop s ht y).2.2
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
  have hfield (y : Plane) : un s y=canonicalVelocity (ClusterEnergy.vorticity strength (fun j => ν j s)) y+Vn s y := by
    rw [←hExt y]
    dsimp only [ClusterVarianceDynamics.exteriorField,ClusterVarianceDynamics.clusterVorticity]
    abel
  let e := fun i => deriv (centroid (ν i)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
  let ext := fun i => CentroidDynamics.exteriorError (ν i) Vn s
  have hData (i : Fin 4) := SourceCentroidRateScaling.source_data hT hd hτp hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr i) (h1 i) (hTop i) (hc i) (hμ i)
  have hD (i : Fin 4) : HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s :=
    (hData i).2.2.2 s hs
  have hsrc (i : Fin 4) := CentroidDynamics.sourceRate_eq_centroidRate
    strength ν un Vn hN1 hNT hNm huN hSpeedN hfield i
  have heq (i : Fin 4) : e i=CentroidDynamics.internalError strength ν i s+ext i := by
    change deriv (centroid (ν i)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i=_
    rw [(hD i).deriv,←(hsrc i).2.2.2,CentroidDynamics.sourceRate]
    have hpoint : CentroidDynamics.pointVelocity strength ν Vn i s=
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i := rfl
    rw [hpoint]
    dsimp only [ext]
    abel
  have hCancel : Loff (fun i => CentroidDynamics.internalError strength ν i s)=0 := by
    simpa only [CentroidDynamics.internalError] using
      SourceOffsetInternalCancellation.loff_internal_error_eq_zero hN1 hNT
  refine ⟨hExt,?_,?_⟩
  · intro i
    have hMom := (SourceNormalizedCentroidC1.source_data hT hd hτp hS htin hEnd
      hflow hΩtr hΩ1 hΩTop (htr i) (h1 i) (hTop i) (hc i) (hμ i)).2.2.1 s hsC
    exact ⟨hMom.1,hMom.2.1,hN1 i,hNT i,hNpos i,hNm i,
      (hsrc i).1,(hsrc i).2.1,(hsrc i).2.2.1,hD i,heq i⟩
  · change Loff e=Loff ext
    calc
      Loff e=Loff (fun i => CentroidDynamics.internalError strength ν i s)+Loff ext := by
        rw [←map_add]
        congr 1
        funext i
        exact heq i
      _=Loff ext := by rw [hCancel,zero_add]

end EulerLean.Patch.SourceNormalizedOffsetCancellationC1
