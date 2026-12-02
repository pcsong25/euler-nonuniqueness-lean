import EulerLean.Patch.SourceNormalizedOffsetCancellationC1
import EulerLean.Patch.SourceOffsetExteriorAveraging
import EulerLean.Patch.HierarchyNormalizedSourceHessianSharpAt
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Original-data sharp normalized offset error at one actual query.
The entire exact centroid/cancellation packet is retained before square
moments and the finite whole-union Hessian packet. A genuine closed core
is converted AE to the open ball of the SAME radius by sphere-nullity.
All variances remain literal; no concentration or stopped-interval removal. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedOffsetErrorSharpAt
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex.ConfigurationField Vortex.SourceOffsetProjection CorrectedEnergyStatic MaterialStreamHessian
open scoped ENNReal Topology

theorem bound_at {T q L δ r S : ℝ} (hT : 0<T) (hq : 3≤q) (hL : Real.log 8≤L)
    (hδ : 0<δ) (hδmax : δ≤1/64) (hr : 0<r) {n N : ℕ} (hnN : n≤N)
    (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n) (hS : 0≤S)
    {tin : ℝ} (htin : 0≤tin) (hEnd : tin+Scales.tau q L n*S≤T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ k≤N, ∀ i, Flow.ExactTransportOn T (μ k i) (μ₀ k i) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k≤N, ∀ i, MemLp (μ₀ k i) 1 volume)
    (hTop : ∀ k≤N, ∀ i, MemLp (μ₀ k i) ⊤ volume)
    (hpos : ∀ k≤N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0≤μ₀ k i x)
    (hmass : ∀ k≤N, ∀ i, (∫ x : Plane, μ₀ k i x)=1)
    (hc : ∀ i, HasCompactSupport (μ₀ n i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ n i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (s : ℝ) (hs : s∈Ioo (0 : ℝ) S) (Z : Plane)
    (hMacro : ∀ k≤N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) →
        μ k i (time tin (Scales.tau q L n) s) x=0)
    (hCore : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (centers (μ n) i (time tin (Scales.tau q L n) s))
        (Scales.d q L n*r) → μ n i (time tin (Scales.tau q L n) s) x=0) :
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let τ:=Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vp := ClusterVarianceDynamics.exteriorField (fun j => Γ*strength j) (μ n)
      (fun t => canonicalVelocity (Ω t))
    let Vn := velocity tin τ d Vp
    let e := fun i => deriv (centroid (ν i)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
    let ext := fun i => CentroidDynamics.exteriorError (ν i) Vn s
    let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
    let Nn:=SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s
    ((∀ y, ClusterVarianceDynamics.exteriorField strength ν un s y=Vn s y) ∧
    (∀ i,
      Integrable (fun x : Plane => (μ n) i (time tin τ s) x • x) volume ∧
      Integrable (fun y : Plane => ν i s y • y) volume ∧
      MemLp (ν i s) 1 volume ∧ MemLp (ν i s) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0≤ν i s y) ∧ (∫ y : Plane, ν i s y)=1 ∧
      Integrable (fun y : Plane => ν i s y • un s y) volume ∧
      Integrable (fun y : Plane => ν i s y • Vn s y) volume ∧
      Integrable (fun y : Plane => ν i s y • (Vn s y-Vn s (centroid (ν i) s))) volume ∧
      HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s ∧
      e i=CentroidDynamics.internalError strength ν i s+ext i) ∧
    Loff e=Loff ext) ∧
    (∀ i,
      Integrable (fun x : Plane=>μ n i (time tin τ s) x*‖x-center (μ n i (time tin τ s))‖^2) volume ∧
      Integrable (fun y : Plane=>ν i s y*‖y-center (ν i s)‖^2) volume ∧
      variance (ν i s)=(d⁻¹)^2*variance (μ n i (time tin τ s)) ∧
      0≤variance (μ n i (time tin τ s)) ∧ 0≤variance (ν i s)) ∧
    (eLpNorm (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
        ((volume : Measure Plane).restrict Nn)<⊤ ∧
      MemLp (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
        ((volume : Measure Plane).restrict Nn) ∧
      0≤Hn ∧ Hn≤256*(Scales.h L)^3 ∧ Hn≤256*(Scales.positionRatio q L n)^3) ∧
    ‖Loff e‖≤128*(Scales.positionRatio q L n)^3*∑ i:Fin 4,variance (ν i s) := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ s
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vp:=ClusterVarianceDynamics.exteriorField (fun i=>Scales.Gamma q L n*strength i) (μ n)
    (fun t=>canonicalVelocity (Ω t))
  let Vn:=velocity tin τ d Vp
  let Wn:=ClusterVarianceDynamics.exteriorField strength ν un
  let e:=fun i=>deriv (centroid (ν i)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
  let Nn:=SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hsC:=Ioo_subset_Icc_self hs
  have ht : t∈Icc (0 : ℝ) T:=by
    dsimp only [t,time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hsC.1),
      by linarith only [mul_le_mul_of_nonneg_left hsC.2 hτ.le,hEnd]⟩
  have hOld:=SourceNormalizedOffsetCancellationC1.offset_error_at hT hd (Scales.Gamma_pos q L n) rfl
    hS htin hEnd hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN)
    (hpos n hnN) (hmass n hnN) hc hμ s hs
  have hp (k : ℕ) (hk : k≤N) (i : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr k hk i t ht) (memLp_one_iff_integrable.mp (h1 k hk i)) (hpos k hk i)
  have hCT (k : ℕ) (hk : k≤N) (i : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk i) (hTop k hk i) t ht).1
  have hC1 (k : ℕ) (hk : k≤N) (i : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk i) (h1 k hk i) t ht).1
  have hCenters (i : Fin 4) : centers (μ n) i t∈
      Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hC1 n hnN i) (hCT n hnN i)
      (hp n hnN i).2.1 ((hp n hnN i).2.2.trans (hmass n hnN i))
      (mul_pos hδ (Scales.R_pos L n)).le (hMacro n hnN i)).2.2
  have hMom (i : Fin 4) := SourceProbabilityMoments.centered_moment hd (hCT n hnN i)
    (hMacro n hnN i) (hp n hnN i).2.1 2
  have hMean (i : Fin 4) : centers ν i s=d⁻¹ • centers (μ n) i t:=(hMom i).2.2.1
  have hSquare (i : Fin 4) :
      Integrable (fun x : Plane=>μ n i t x*‖x-center (μ n i t)‖^2) volume ∧
      Integrable (fun y : Plane=>ν i s y*‖y-center (ν i s)‖^2) volume ∧
      variance (ν i s)=(d⁻¹)^2*variance (μ n i t) ∧
      0≤variance (μ n i t) ∧ 0≤variance (ν i s):=
    ⟨(hMom i).2.2.2.1,(hMom i).2.2.2.2.1,(hMom i).2.2.2.2.2.1,
      (hMom i).2.2.2.2.2.2.1,(hMom i).2.2.2.2.2.2.2⟩
  have hCoreN (i : Fin 4) : ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (center (ν i s)) r→ν i s y=0:=
    (SourceCenteredCarrierScalingC1.properties (r:=r) hd (hCT n hnN i) (hMacro n hnN i)).2.2.2.mp (hCore i)
  have hOpenCore (i : Fin 4) : ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.ball (center (ν i s)) r→ν i s y=0:=by
    have hSphere : ∀ᵐ y ∂(volume : Measure Plane), y∉Metric.sphere (center (ν i s)) r:=by
      apply ae_iff.mpr
      have hSet : {y : Plane | ¬y∉Metric.sphere (center (ν i s)) r}=
          Metric.sphere (center (ν i s)) r:=by ext y; simp
      rw [hSet]
      exact Measure.addHaar_sphere (volume : Measure Plane) (center (ν i s)) r
    filter_upwards [hCoreN i,hSphere] with y hy hsphere
    intro hout
    apply hy
    intro hclosed
    apply hsphere
    rw [←Metric.closedBall_sdiff_ball]
    exact ⟨hclosed,hout⟩
  have hε (i : Fin 4) : |strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hSharpRaw:=HierarchyNormalizedSourceHessianSharpAt.bound_at hq hL hδ hδmax hr hnN hMargin
    strength hε hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht Z hMacro hCenters
  have hW : Wn s=Vn s:=funext hOld.1
  have hHess :
      eLpNorm (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
          ((volume : Measure Plane).restrict Nn)<⊤ ∧
      MemLp (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
          ((volume : Measure Plane).restrict Nn) ∧
      0≤Hn ∧ Hn≤256*(Scales.h L)^3 ∧ Hn≤256*(Scales.positionRatio q L n)^3:=by
    change eLpNorm (fderiv ℝ (fderiv ℝ (Wn s))) ⊤ _<⊤ ∧
      MemLp (fderiv ℝ (fderiv ℝ (Wn s))) ⊤ _ ∧
      0≤SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Wn s ∧
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Wn s≤256*(Scales.h L)^3 ∧
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Wn s≤
        256*(Scales.positionRatio q L n)^3 at hSharpRaw
    simpa only [Nn,Hn,SourceExteriorNormIdentification.hessianNorm,
      spatialHessian,spatialJacobian,Function.uncurry,hW] using hSharpRaw
  let U:=Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  have hVp : Vp t=HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t):=by
    funext x
    exact (HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN strength
      hflow hΩtr μ μ₀ htr hInit h1 hTop t ht x).2.2
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) (Vp t) U:=by
    rw [hVp]
    exact (HierarchyExteriorSpatialRegularity.spatially_smooth hL hδ.le hδmax strength
      (fun k i=>μ k i t) Z (fun k hk i=>(hp k hk i).1) hMacro).1
  have hTube (i : Fin 4) (x : Plane) (hx : x∈Metric.closedBall (centers (μ n) i t) (d*(2*r))) : x∈U:=by
    have htri:=dist_triangle x (centers (μ n) i t) (Z+(Scales.R L n : Plane))
    have hxc:=Metric.mem_closedBall.mp hx
    have hbc:=Metric.mem_closedBall.mp (hCenters i)
    change dist x (Z+(Scales.R L n : Plane))<2*δ*Scales.R L n
    nlinarith only [htri,hxc,hbc,hMargin,mul_pos hd hr]
  let Un:=(fun y : Plane=>d • y) ⁻¹' U
  have hUn : IsOpen Un:=Metric.isOpen_ball.preimage (continuous_const_smul d)
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Vn s) Un:=
    SourceNormalizationRegularityC1.spatially_smooth tin τ d s hSlice
  have hTubeN (i : Fin 4) (y : Plane) (hy : y∈Metric.closedBall (centers ν i s) (2*r)) : y∈Un:=by
    have hb : d • centers ν i s=centers (μ n) i t:=by
      rw [hMean,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    apply hTube i (d • y)
    rw [←hb,Metric.mem_closedBall,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy) hd.le
  have hG:=(contDiffOn_infty_iff_fderiv_of_isOpen hUn).mp hSmooth
  have hH:=(contDiffOn_infty_iff_fderiv_of_isOpen hUn).mp hG.2
  have hFields (i : Fin 4) : ContinuousOn (fderiv ℝ (fderiv ℝ (Vn s)))
      (Metric.closedBall (centers ν i s) (2*r)):=hH.2.continuousOn.mono (hTubeN i)
  have hCap (i : Fin 4) (y : Plane) (hy : y∈Metric.closedBall (centers ν i s) (2*r)) :
      ‖fderiv ℝ (fderiv ℝ (Vn s)) y‖≤Hn:=by
    change _≤(eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤
      ((volume : Measure Plane).restrict (⋃ i,Metric.ball (centers ν i s) (2*r)))).toReal
    rw [CompactBallEssentialNorm.toReal_eLpNorm_top_iUnion_balls_eq
      (E:=Plane→L[ℝ](Plane→L[ℝ]Plane)) (b:=fun i=>centers ν i s)
      (f:=fderiv ℝ (fderiv ℝ (Vn s))) (by positivity : 0<2*r) hFields]
    exact_mod_cast (CompactBallEssentialNorm.nnnorm_le_closedBallNorm (hFields i) hy).trans
      (Finset.le_sup (f:=fun i=>CompactBallEssentialNorm.closedBallNorm (centers ν i s) (2*r)
        (fderiv ℝ (fderiv ℝ (Vn s)))) (Finset.mem_univ i))
  have hV2 (i : Fin 4) (y : Plane) (hy : ‖y-center (ν i s)‖<2*r) : ContDiffAt ℝ 2 (Vn s) y:=
    (hSmooth.contDiffAt (hUn.mem_nhds (hTubeN i y (Metric.mem_closedBall.mpr (by
      simpa only [dist_eq_norm,CorrectedEnergyStatic.center,ClusterCorrectedTransport.centers,centroid]
        using hy.le))))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞)≤⊤))
  have hAverage:=SourceOffsetExteriorAveraging.norm_loff_average_le hr
    (fun i=>(hOld.2.1 i).2.2.2.1) (fun i=>(hOld.2.1 i).2.2.2.2.1)
    (fun i=>(hOld.2.1 i).2.2.2.2.2.1) hOpenCore hV2 (fun i y hy=>hCap i y (by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact hy.le))
  have hA : 0≤∑ i:Fin 4,variance (ν i s):=Finset.sum_nonneg fun i _=>(hSquare i).2.2.2.2
  have hCancel : Loff e=Loff (fun i=>CentroidDynamics.exteriorError (ν i) Vn s):=hOld.2.2
  refine ⟨hOld,hSquare,hHess,?_⟩
  calc
    ‖Loff e‖≤(Hn/2)*∑ i:Fin 4,variance (ν i s):=by
      rw [hCancel]
      exact hAverage.2
    _≤((256*(Scales.positionRatio q L n)^3)/2)*∑ i:Fin 4,variance (ν i s):=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hHess.2.2.2.2 (by norm_num)) hA
    _=128*(Scales.positionRatio q L n)^3*∑ i:Fin 4,variance (ν i s):=by ring

end EulerLean.Patch.HierarchyNormalizedOffsetErrorSharpAt
