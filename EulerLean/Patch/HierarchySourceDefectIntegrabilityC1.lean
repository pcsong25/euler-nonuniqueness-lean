import EulerLean.Patch.HierarchySourceDefectBoundC1
import EulerLean.Patch.SourceMeanNormalizationC0
import EulerLean.Patch.PhysicalHierarchySourceSpatialNormC0
import EulerLean.Patch.IntervalSignedVarianceTransport
import EulerLean.Vortex.SourceShapePathContinuity

/-!
# Actual whole-slab normalized source-defect integrability

Source (3.11),(4.8)--(4.9), PDF pp.23--24,34. The ORIGINAL whole stopped
slab [0,T] has honest source chart/separation/carrier geometry. Its
canonical total and SAME tag transports derive velocity ASM/speed,
centroid/mean AC, the actual physical action rotation AC, and literal
normalized W L1 by the proved mean normalization. S=T/tau, tin=0;
no pre-entry chart assertion is silently imposed for a later stage.

The SAME actual chart derives shape C0 without phase continuity. Actual
physical norm continuity and exact scaling derive normalized H C0;
actual transported variance and genuine weighted moment scaling derive
the normalized total variance C0. No W, shape, H or variance measurability/
integrability, derivative, numerical cost or concentration is an input.
Later-stage use requires genuine original-flow restriction/restart.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceDefectIntegrabilityC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology NNReal

/-- Derive all qualitative integrability inputs before a prefix comparison. -/
theorem qualitative {T q L δ r ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hr : 0<r) (hell : 0<ell)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0:ℝ) T))
    (hcarrier : ∀ t∈Icc (0:ℝ) T, ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t∈Icc (0:ℝ) T, ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n))
    (A0 U0 V0 θ : ℝ → ℝ) (ξ : ℝ → Plane)
    (hA : ∀ t∈Icc (0:ℝ) T, |A0 t-1|≤1/16)
    (hU : ∀ t∈Icc (0:ℝ) T, |U0 t|≤1/16)
    (hV : ∀ t∈Icc (0:ℝ) T, |V0 t|≤1/16)
    (hchart : ∀ t∈Icc (0:ℝ) T, CenteredChart.axesCLM
      (fun j=> (Scales.d q L n)⁻¹ • centers (μ n) j t)=
        FullChartSmooth.inverseTuple ((A0 t,U0 t,V0 t),(θ t,ξ t)))
    (hsep : ∀ t∈Icc (0:ℝ) T, ∀ i j, j≠i → ell≤
      ‖(Scales.d q L n)⁻¹ • centers (μ n) i t-(Scales.d q L n)⁻¹ • centers (μ n) j t‖) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let S:=T/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)
    Integrable Wn ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ContinuousOn (fun s=>|U0 (time 0 τ s)|+|V0 (time 0 τ s)|+‖ξ (time 0 τ s)‖) (Icc 0 S) ∧
      ContinuousOn (SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn) (Icc 0 S) ∧
      ContinuousOn (fun s=>∑ j,CorrectedEnergyStatic.variance (ν j s)) (Icc 0 S) := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let u:=fun t=>canonicalVelocity (Ω t)
  let b:=centers (μ n)
  let bn:=fun t j=>d⁻¹ • b j t
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d u
  let Vp:=ClusterVarianceDynamics.exteriorField (fun j=>Scales.Gamma q L n*strength j) (μ n) u
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0<S:=div_pos hT hτ
  have hEnd : 0+τ*S≤T:=by dsimp only [S];rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTime (s : ℝ) (hs : s∈Icc (0:ℝ) S) : time 0 τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  have hTotal:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>1) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hTotal
  obtain ⟨huC,U,hU0,_,_,_,_,_,hspeed,_⟩:=hTotal
  have huASM : AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ,Function.uncurry,u] using!
      huC.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hb (j : Fin 4) : AbsolutelyContinuousOnInterval (b j) 0 T:=
    (CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr n hnN j)
      (memLp_one_iff_integrable.mp (h1 n hnN j)) (hc n hnN j) (hμ n hnN j)).2.1
  have hbC (j : Fin 4) : ContinuousOn (b j) (Icc (0:ℝ) T):=
    (hb j).continuousOn.mono Icc_subset_uIcc
  have hbnC : ContinuousOn bn (Icc (0:ℝ) T):=
    continuousOn_pi.mpr (fun j=>(hbC j).const_smul d⁻¹)
  have hShape:=SourceShapePathContinuity.continuous_coordinates bn A0 U0 V0 θ ξ hbnC hA hU hV hchart
  have hAct (t : ℝ) (ht : t∈Icc (0:ℝ) T) : SourceActionRotationC0.action d (μ n) t=A0 t:=by
    have hhalf (a b:Plane) : (d⁻¹ • a-d⁻¹ • b)/(2:Plane)=(2*d)⁻¹ • (a-b):=by
      simp only [Complex.real_smul,div_eq_mul_inv]
      push_cast
      simp only [mul_inv_rev]
      ring
    change Intrinsic.A ((2*d)⁻¹ • (b 0 t-b 1 t)) ((2*d)⁻¹ • (b 2 t-b 3 t))=A0 t
    rw [←hhalf,←hhalf]
    change Intrinsic.A (CenteredChart.axesCLM (bn t)).1.1 (CenteredChart.axesCLM (bn t)).1.2=A0 t
    rw [hchart t ht]
    exact (Reconstruction.fromSaddle_coordinates _ _ _ _ (by linarith [(abs_le.mp (hA t ht)).1])
      (hU t ht) (hV t ht)).1
  have hChartA (t : ℝ) (ht : t∈Icc (0:ℝ) T) : 1/2≤SourceActionRotationC0.action d (μ n) t:=by
    rw [hAct t ht]
    linarith [(abs_le.mp (hA t ht)).1]
  have hSepP (t : ℝ) (ht : t∈Icc (0:ℝ) T) (i j : Fin 4) (hij : j≠i) :
      d*ell≤‖b i t-b j t‖:=by
    have hh:=hsep t ht i j hij
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le] at hh
    have hh':=mul_le_mul_of_nonneg_left hh hd.le
    simpa only [←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul] using hh'
  have hRotation:=SourceActionRotationC0.rotation_data hT hτ hd hflow (htr n hnN) (h1 n hnN)
    (hc n hnN) (hμ n hnN) huASM hU0 hspeed hChartA
  have hCluster:=TransportedClusterCanonicalRegularity.source_field_inputs hT.le
    (fun j=>Scales.Gamma q L n*strength j) hflow (htr n hnN) (h1 n hnN) (hTop n hnN)
  have hVpC : ContinuousOn (Function.uncurry Vp) (Icc (0:ℝ) T ×ˢ univ):=huC.sub hCluster.1
  have hNorm:=SourceMeanNormalizationC0.source_data (τ:=τ) hT hd (Scales.Gamma_pos q L n) rfl hS.le
    (by norm_num : (0:ℝ)≤0) hEnd (mul_pos hd hell) strength hflow (htr n hnN) (h1 n hnN)
    (hTop n hnN) (hc n hnN) (hμ n hnN) huASM hU0 hspeed hSepP hRotation.2.1
    (D:=fun _=>Icc (0:ℝ) T ×ˢ univ) (fun _=>hVpC) (fun t ht _=>⟨ht,mem_univ _⟩)
  have hExt (s:ℝ) (hs:s∈Icc (0:ℝ) S) : Vn s=velocity 0 τ d Vp s:=by
    funext x
    exact (SourceNormalizationExteriorC1.transported_exteriorField hd (Scales.Gamma_pos q L n)
      rfl 0 strength hflow (htr n hnN) (h1 n hnN) (hTop n hnN) s (hTime s hs) x).2.2
  have hWnI : Integrable (fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ))
      ((volume:Measure ℝ).restrict (Icc 0 S)):=by
    apply hNorm.2.2.2.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [PrescribedExteriorTransport.sourceDefect,PrescribedExteriorTransport.sourceRelativeVelocity,
      PrescribedExteriorTransport.sourcePointVelocity,hExt s hs]; rfl
  have hTimeC : ContinuousOn (fun s=>time 0 τ s) (Icc (0:ℝ) S):=by dsimp only [time];fun_prop
  have hShapeC : ContinuousOn (fun s=>|U0 (time 0 τ s)|+|V0 (time 0 τ s)|+‖ξ (time 0 τ s)‖)
      (Icc (0:ℝ) S):=
    ((hShape.2.1.comp hTimeC hTime).abs.add (hShape.2.2.1.comp hTimeC hTime).abs).add
      (hShape.2.2.2.comp hTimeC hTime).norm
  let Vr:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k j=>μ k j t)
  let Hp:=SourceExteriorNormIdentification.hessianNorm (2*(d*r)) b Vr
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
  have hNorms:=PhysicalHierarchySourceSpatialNormC0.properties hT.le hL hδ.le hδmax
    (mul_pos hd hr) q N n strength (by nlinarith only [hMargin,mul_pos hd hr])
    hZ b hbC hCenters hflow μ μ₀ htr h1 hTop hcarrier
  have hHpC : ContinuousOn Hp (Icc (0:ℝ) T):=hNorms.2.1
  have hQual:=PhysicalHierarchyClosedSpatialContinuity.continuous_spatial_jets
    hT.le hL hδ.le hδmax q N n strength hZ hflow μ μ₀ htr h1 hTop hcarrier
  have hCent (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) :
      centers ν j s=SourceNormalizationJetsC1.centers 0 τ d b j s:=
    ((SourceNormalizedCentroidC1.source_data hT hd hτ hS.le (by norm_num) hEnd hflow hΩtr hΩ1 hΩTop
      (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hc n hnN j) (hμ n hnN j)).2.2.1 s hs).2.2
  have hHIdent (s:ℝ) (hs:s∈Icc (0:ℝ) S) : Hn s=τ*d*Hp (time 0 τ s):=by
    have ht:=hTime s hs
    have hReceive (j:Fin 4) (x:Plane) (hx:x∈Metric.closedBall (b j (time 0 τ s)) (d*(2*r))) :
        x∈Metric.ball (Z (time 0 τ s)+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=by
      have htri:=dist_triangle x (b j (time 0 τ s)) (Z (time 0 τ s)+(Scales.R L n:Plane))
      have hxb:=Metric.mem_closedBall.mp hx
      have hbZ:=Metric.mem_closedBall.mp (hCenters _ ht j)
      change dist x (Z (time 0 τ s)+(Scales.R L n:Plane))<2*δ*Scales.R L n
      nlinarith only [htri,hxb,hbZ,hMargin,mul_pos hd hr]
    have hNN:=SourceNormalizationNormsC1.spatial_norms (τ:=τ) hd (Scales.Gamma_pos q L n) rfl
      (by positivity : 0<2*r) 0 s b Vr Metric.isOpen_ball (hQual.1 _ ht) hReceive
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh⟩:=hNN
    have hRemote : Vn s=velocity 0 τ d Vr s:=by
      funext x
      exact (HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN strength hflow hΩtr
        μ μ₀ htr hInit h1 hTop 0 s ht x).2.2.2.2
    change (eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤
      ((volume:Measure Plane).restrict (⋃ j,Metric.ball (centers ν j s) (2*r)))).toReal=τ*d*Hp (time 0 τ s)
    rw [hRemote]
    simpa only [SourceExteriorNormIdentification.hessianNorm,SourceExteriorNormIdentification.neighborhood,
      hCent s hs,show d*(2*r)=2*(d*r) by ring,Hp] using! hh
  have hHnC : ContinuousOn Hn (Icc (0:ℝ) S):=
    ((hHpC.comp hTimeC hTime).const_mul (τ*d)).congr (fun s hs=>hHIdent s hs)
  have hVarRaw:=IntervalSignedVarianceTransport.signed_variance_transport hT strength (μ n) (μ₀ n)
    hflow (htr n hnN) (h1 n hnN) (hTop n hnN) (hmass n hnN) (hc n hnN) (hμ n hnN)
    huASM hU0 hspeed
  have hVarSum (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      (∑ j,CorrectedEnergyStatic.variance (ν j s))=
        (d⁻¹)^2*∑ j,CorrectedEnergyStatic.variance (μ n j (time 0 τ s)):=by
    have ht:=hTime s hs
    have heq (j:Fin 4) : CorrectedEnergyStatic.variance (ν j s)=
        (d⁻¹)^2*CorrectedEnergyStatic.variance (μ n j (time 0 τ s)):=by
      have hcur:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j)
        (hTop n hnN j) _ ht).1
      have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
        (htr n hnN j _ ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
      exact (SourceProbabilityMoments.variance_and_twentyFourth hd hcur (hcarrier _ ht n hnN j) hp.2.1).2.2.1
    simp_rw [heq]
    rw [Finset.mul_sum]
  have hVarC : ContinuousOn (fun s=>∑ j,CorrectedEnergyStatic.variance (ν j s)) (Icc (0:ℝ) S):=
    ((hVarRaw.2.2.2.2.2.comp hTimeC hTime).const_mul ((d⁻¹)^2)).congr
      (fun s hs=>hVarSum s hs)
  exact ⟨hWnI,hShapeC,hHnC,hVarC⟩

end EulerLean.Patch.HierarchySourceDefectIntegrabilityC1
