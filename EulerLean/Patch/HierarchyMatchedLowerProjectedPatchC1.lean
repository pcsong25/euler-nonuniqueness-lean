import EulerLean.Patch.HierarchyMatchedLowerPointRemainderC1
import EulerLean.Patch.PointwiseClusterReplacement
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Vortex.SourceProjectedExteriorDifference

/-!
# Actual SAME-family projected patch differences

Source49: the actual chart Jacobian acts on the actual point remainder.
Both Jacobian change and proportional remainder change are retained.
The reference absolute remainder is derived internally and is used ONLY
multiplied by the true chart-parameter difference. Native graph ages,
original physical clocks and all THREE signed companion terms remain.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerProjectedPatchC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 Vortex FullChartSmooth ConfigurationField
open scoped ENNReal Topology

/-- The common PARAMETER box is convex; no physical-image segment is supplied. -/
private theorem chart_action_bound : ∃ C:ℝ,1≤C ∧∀(θ0:ℝ)(p q:Parameters)(e f:Configuration),
    p.1∈smallSaddleBox→q.1∈smallSaddleBox→
    |p.2.1-θ0|≤Real.pi/8→|q.2.1-θ0|≤Real.pi/8→
    ‖p.2.2‖≤1/16→‖q.2.2‖≤1/16→
    ‖(fderiv ℝ (ForwardChart.forward θ0) (inverseTuple p)) (CenteredChart.axesCLM e)-
      (fderiv ℝ (ForwardChart.forward θ0) (inverseTuple q)) (CenteredChart.axesCLM f)‖≤
      C*(‖e-f‖+‖p-q‖*‖f‖):=by
  obtain ⟨Cf,hCf,hForward⟩:=ForwardChart.source_box_forward_derivative_bound
  obtain ⟨Ci,hCi,hInv⟩:=exists_inverseTuple_uniform_derivative_bound
  let Ca:=‖CenteredChart.axesCLM‖
  let C:=max (Cf*Ca) (Cf*Ci*Ca)+1
  refine ⟨C,by
    have hn:0≤max (Cf*Ca) (Cf*Ci*Ca):=
      (mul_nonneg hCf.le (norm_nonneg _)).trans (le_max_left _ _)
    exact le_add_of_nonneg_left hn,?_⟩
  intro θ0 p q e f hp hq hpθ hqθ hpξ hqξ
  let S:Set Parameters:=smallSaddleBox ×ˢ
    (Icc (θ0-Real.pi/8) (θ0+Real.pi/8) ×ˢ Metric.closedBall (0:Plane) (1/16))
  have hS:Convex ℝ S:=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod
      ((convex_Icc _ _).prod (convex_closedBall _ _))
  have hpS:p∈S:=⟨hp,⟨sub_le_comm.mp (abs_sub_le_iff.mp hpθ).2,
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hpθ).1⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hpξ⟩
  have hqS:q∈S:=⟨hq,⟨sub_le_comm.mp (abs_sub_le_iff.mp hqθ).2,
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hqθ).1⟩,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hqξ⟩
  have hθ (a:Parameters) (ha:a∈S):|a.2.1-θ0|≤Real.pi/8:=
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ha.2.1.2,sub_le_comm.mpr ha.2.1.1⟩
  have hξ (a:Parameters) (ha:a∈S):‖a.2.2‖≤1/16:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2.2
  have hDom (a:Parameters) (ha:a∈S):a∈domain:=
    ⟨smallSaddleBox_subset_inverseSaddleDomain ha.1,mem_univ _⟩
  have hForDom (a:Parameters) (ha:a∈S):inverseTuple a∈ForwardChart.domain θ0:=
    LocalChart.physical_subset_forwardDomain θ0
      (LocalChart.inverseTuple_mem_physicalDomain θ0 a
        (LocalChart.source_box_mem_parameterDomain θ0 a ha.1 (hθ a ha)))
  let J:Parameters→(AxesOffset→L[ℝ] Parameters):=fun a=>fderiv ℝ (ForwardChart.forward θ0) (inverseTuple a)
  have hJ (a:Parameters) (ha:a∈S):‖J a‖≤Cf ∧‖fderiv ℝ J a‖≤Cf*Ci:=by
    have hF:=hForward θ0 a ha.1 (hθ a ha) (hξ a ha)
    have hI:=hInv a ha.1 (hξ a ha)
    have hFn:‖J a‖≤Cf:=by
      dsimp only [J]
      exact (le_add_of_nonneg_right
        (norm_nonneg (fderiv ℝ (fderiv ℝ (ForwardChart.forward θ0)) (inverseTuple a)))).trans hF
    have hFnn:‖fderiv ℝ (fderiv ℝ (ForwardChart.forward θ0)) (inverseTuple a)‖≤Cf:=by
      exact (le_add_of_nonneg_left (norm_nonneg (J a))).trans hF
    have hIn:‖fderiv ℝ inverseTuple a‖≤Ci:=by
      exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ inverseTuple) a))).trans hI
    have hJet:=(((ForwardChart.contDiffAt_forward θ0 _ (hForDom a ha)).fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).hasFDerivAt.comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨hFn,?_⟩
    change ‖fderiv ℝ (fderiv ℝ (ForwardChart.forward θ0) ∘ inverseTuple) a‖≤Cf*Ci
    rw [hJet.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hFnn hIn (norm_nonneg _) hCf.le)
  have hJD (a:Parameters) (ha:a∈S):DifferentiableAt ℝ J a:=
    (((ForwardChart.contDiffAt_forward θ0 _ (hForDom a ha)).fderiv_right
      (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)).comp a
        ((contDiffAt_inverseTuple a (hDom a ha)).differentiableAt (by simp))
  have hJL:‖J p-J q‖≤Cf*Ci*‖p-q‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le hJD (fun a ha=>(hJ a ha).2) hqS hpS
  have hSplit:J p (CenteredChart.axesCLM e)-J q (CenteredChart.axesCLM f)=
      J p (CenteredChart.axesCLM (e-f))+(J p-J q) (CenteredChart.axesCLM f):=by
    simp only [map_sub,sub_apply]
    exact (sub_add_sub_cancel _ _ _).symm
  have hNorm:‖J p (CenteredChart.axesCLM e)-J q (CenteredChart.axesCLM f)‖≤
      (Cf*Ca)*‖e-f‖+(Cf*Ci*Ca)*(‖p-q‖*‖f‖):=by
    rw [hSplit]
    apply (norm_add_le _ _).trans
    have he:=((J p).le_opNorm (CenteredChart.axesCLM (e-f))).trans
      (mul_le_mul (hJ p hpS).1 (CenteredChart.axesCLM.le_opNorm (e-f)) (norm_nonneg _) hCf.le)
    have hf:=((J p-J q).le_opNorm (CenteredChart.axesCLM f)).trans
      (mul_le_mul hJL (CenteredChart.axesCLM.le_opNorm f) (norm_nonneg _) (by positivity))
    have he':‖J p (CenteredChart.axesCLM (e-f))‖≤(Cf*Ca)*‖e-f‖:=
      he.trans_eq (mul_assoc _ _ _).symm
    have hf':‖(J p-J q) (CenteredChart.axesCLM f)‖≤(Cf*Ci*Ca)*(‖p-q‖*‖f‖):=
      hf.trans_eq (by
        change (Cf*Ci*‖p-q‖)*(Ca*‖f‖)=(Cf*Ci*Ca)*(‖p-q‖*‖f‖)
        rw [mul_assoc (Cf*Ci) ‖p-q‖ (Ca*‖f‖),
          mul_left_comm ‖p-q‖ Ca ‖f‖,←mul_assoc (Cf*Ci) Ca (‖p-q‖*‖f‖)])
    exact add_le_add he' hf'
  apply hNorm.trans
  have hC1:Cf*Ca≤C:=(le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC2:Cf*Ci*Ca≤C:=(le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact (add_le_add (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hC2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq
      (mul_add _ _ _).symm


/-- OUTPUT only: actual projected remainder, proportional bounds and true chart jets. -/
def ProjectedPatchData (q L T κ Λ R M C σObs τStar:ℝ) (Cchart:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ)
    (G:Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant σObs+256/σObs^3
  let L96:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(96/ell^4)*variance (μ 1 j l t)*position i l t)
  let L384:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t)
  let y:=fun h s i=>d⁻¹ • b h i s
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→
    ‖fun i=>r 0 i t‖≤Cabs*(d/τ)*η^2 ∧
    ∀(θ0:ℝ)(p:Fin 2→Parameters),
    (∀h,(p h).1∈smallSaddleBox)→(∀h,|(p h).2.1-θ0|≤Real.pi/8)→
    (∀h,‖(p h).2.2‖≤1/16)→(∀h,CenteredChart.axesCLM (y h t)=inverseTuple (p h))→
    let J:=fun h=>fderiv ℝ (ForwardChart.forward θ0) (inverseTuple (p h))
    (∀τObs:ℝ,0<τObs→
      let E:=fun h:Fin 2=>fun i:Fin 4=>(τObs/d) • r h i t
      let P:=fun h=>J h (CenteredChart.axesCLM (E h))
      ‖P 1-P 0‖≤Cchart*((τObs/d)*(∑i:Fin 4,L96 i t)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖) ∧
      ‖P 1-P 0‖≤Cchart*((τObs/d)*(∑i:Fin 4,L384 i t)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖)) ∧
    (t∈Ioo (0:ℝ) T→∀h,
      HasDerivAt (fun s=>ForwardChart.forward θ0 (CenteredChart.axesCLM (y h s)))
        (J h (CenteredChart.axesCLM (fun i=>d⁻¹ • point h i t))+
          J h (CenteredChart.axesCLM (fun i=>d⁻¹ • remote h t (b h i t)))+
          J h (CenteredChart.axesCLM (fun i=>d⁻¹ • r h i t))) t)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cchart:ℝ,1≤Cchart ∧
    let R:=σObs/4
    let Ctotal:=(512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban:=16/cGap
    let M:=7*Ctotal*Ban
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τStar≤κ/4 ∧
      ∀{H:Fin 2→ℝ}{T q L δ:ℝ}{n:ℕ}{N:Fin 2→ℕ},
      0<T→(∀b,T≤H b)→3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0≤δ→δ≤1/64→Scales.h L/2≤δ→(∀b,n≤N b)→(∀j:Fin n,Scales.eta q L j<η₀)→
      ∀(ε:Fin 4→ℝ),(∀j,|ε j|=1)→
      ∀{Ω:Fin 2→ℝ→Plane→ℝ}{Ω₀:Fin 2→Plane→ℝ}
        {X Y:Fin 2→ℝ→Plane→Plane},
      (∀b,Flow.IsInvertibleRegularLagrangianFlowOn (H b) (fun t=>canonicalVelocity (Ω b t)) (X b) (Y b))→
      (∀b,Flow.ExactTransportOn (H b) (Ω b) (Ω₀ b) (X b))→
      (∀b,MemLp (Ω₀ b) 1 volume)→(∀b,MemLp (Ω₀ b) ⊤ volume)→
      ∀(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
        (σ:Fin 2→ℝ→ℕ→ℝ),
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,cGap≤σ b t j)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,σ b t j≤1)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j:Fin n,σ b t j=σObs)→
      (∀b,∀j≤N b,∀l,Flow.ExactTransportOn (H b) (μ b j l) (μ₀ b j l) (X b))→
      (∀b,Ω₀ b=ᵐ[volume] HierarchyVelocitySplitting.density q L (N b) ε (μ₀ b))→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) 1 volume)→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) ⊤ volume)→
      (∀b,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ b j l y)→
      (∀b,∀j≤N b,∀l,(∫y:Plane,μ₀ b j l y)=1)→
      (∀b,∀j≤N b,∀l,HasCompactSupport (μ₀ b j l))→
      (∀b,∀j≤N b,∀l,AEStronglyMeasurable (Function.uncurry (μ b j l))
        (((volume:Measure ℝ).restrict (Icc 0 (H b))).prod (volume:Measure Plane)))→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l:Fin 4,∀v∈Finset.univ.erase l,
        σ b t j*Scales.d q L j≤‖centroid (μ b j l) t-centroid (μ b j v) t‖)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (TransportedCanonicalReference.reference (H b) (Ω b) t+(Scales.R L j:Plane))
          (δ*Scales.R L j)→μ b j l t y=0)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (centroid (μ b j l) t) (σ b t j*Scales.d q L j/32)→μ b j l t y=0)→
      ∀(b₀:Fin 2→Fin n→Fin 4→Plane),
      (∀b,∀j:Fin n,∀l,μ₀ b j l=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L j) (b₀ b j l))→
      ∃G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ,
        (∀(j:Fin n)(l:Fin 4),DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R)
          (M:=M) (C:=C) (τStar:=τStar) hκ N ε μ j l (G j l)) ∧
        (∀(j:Fin n)(l:Fin 4),PhysicalDonorData q L T κ Λ R C τStar N ε μ j l (G j l)) ∧
        (∀(k:Fin n)(i:Fin 4),∀t∈Icc (0:ℝ) T,
          (∀j:Fin n,t/Scales.tau q L j≤τStar)→
        ReceiverBound q L κ Λ σObs ε μ G k i t) ∧
        (∀(j:Fin n)(l:Fin 4),CentroidRemainderData q L T κ Λ R M C τStar N ε μ Ω j l (G j l)) ∧
        (∀j:Fin n,PointCovarianceData q L T κ Λ σObs τStar ε μ j (G j)) ∧
        (∀j:Fin n,PointRemainderData q L T κ Λ R M C σObs τStar N ε μ j (G j)) ∧
        ∀j:Fin n,ProjectedPatchData q L T κ Λ R M C σObs τStar Cchart N ε μ j (G j) :=by
  obtain ⟨Cchart,hCchart,hChart⟩:=chart_action_bound
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=
    HierarchyMatchedLowerPointRemainderC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,?_⟩
  intro j
  dsimp only [ProjectedPatchData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let obs:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-Vp h i t (b h i t)
  let Q:=fun h i l t=>canonicalVelocity (fun y=>Γ l*μ h j l t y) (b h i t)-
    (Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant σObs+256/σObs^3
  let L96:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(96/ell^4)*variance (μ 1 j l t)*position i l t)
  let L384:=fun i t=>B i t+∑l∈Finset.univ.erase i,|Γ l| *
    ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t)
  let y:=fun h s i=>d⁻¹ • b h i s
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hΓp:0<Scales.Gamma q L j:=Scales.Gamma_pos q L j
  have hjN (h:Fin 2):j.val≤N h:=j.isLt.le.trans (hnN h)
  intro t ht hClock
  have htH:t∈Icc (0:ℝ) (H 0):=⟨ht.1,ht.2.trans (hTH 0)⟩
  have hP (h:Fin 2) (i:Fin 4):=((hCentroid j i) t ht hClock).1 h
  have hCovt:=(hCov j) t ht hClock
  have hRem (i:Fin 4):=(hRemainder j) t ht hClock i
  have hσ1:σObs≤1:=by simpa only [hMatched 0 t ht j] using hσhi 0 t ht j (hjN 0)
  have hMargin':Scales.h L*σObs/4≤δ:=by
    have hh:=mul_le_mul_of_nonneg_left hσ1 (Scales.h_pos L).le
    nlinarith only [hh,hMargin,(Scales.h_pos L)]
  have hc1cur (k:ℕ) (hk:k≤N 0) (l:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow 0) (htr 0 k hk l)
      (h1 0 k hk l) t htH).1
  have hProb (k:ℕ) (hk:k≤N 0) (l:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    ((hflow 0).inverse_at t htH) (htr 0 k hk l t htH)
      (memLp_one_iff_integrable.mp (h1 0 k hk l)) (hpos 0 k hk l)
  have hMass (k:ℕ) (hk:k≤N 0) (l:Fin 4):(∫x:Plane,μ 0 k l t x)=1:=
    (hProb k hk l).2.2.trans (hmass 0 k hk l)
  have hMacro (i:Fin 4):b 0 i t∈Metric.closedBall
      (TransportedCanonicalReference.reference (H 0) (Ω 0) t+(Scales.R L j:Plane)) (δ*Scales.R L j):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hP 0 i).1 (hP 0 i).2.1
      (hP 0 i).2.2.1 (hP 0 i).2.2.2.1 (mul_nonneg hδ (Scales.R_pos L j).le)
      (hcarrier 0 t ht j (hjN 0) i)).2.2
  have hSep (i l:Fin 4) (hli:l≠i):σObs*d≤‖b 0 i t-b 0 l t‖:=by
    simpa only [hMatched 0 t ht j,d,b,TransportMoment.centroid,CorrectedEnergyStatic.center] using
      hsep 0 t ht j (hjN 0) i l (Finset.mem_erase.mpr ⟨hli,Finset.mem_univ l⟩)
  have hLocal0 (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (b 0 i t) (σObs*d/32)→μ 0 j i t x=0:=by
    simpa only [hMatched 0 t ht j,d,b,TransportMoment.centroid,CorrectedEnergyStatic.center] using hLocal 0 t ht j (hjN 0) i
  have hObsAbs (i:Fin 4):‖obs 0 i t‖≤
      4*HierarchyCentroidAverage.hessianConstant σObs*(d/τ)*η^2:=by
    have hh:=HierarchyCentroidAverage.point_error hq hL hScale hδ hδmax hObs hσ1 hMargin' (hjN 0) ε hε
      (fun k l=>μ 0 k l t) i (TransportedCanonicalReference.reference (H 0) (Ω 0) t)
      (fun k hk l=>memLp_one_iff_integrable.mp (hc1cur k hk l)) (hP 0 i).2.1
      (fun k hk l=>(hProb k hk l).2.1) hMass (hcarrier 0 t ht) (hMacro i)
      (fun l hl=>hSep i l (Finset.mem_erase.mp hl).1) hLocal0
    have hhBound:=hh.2.2
    change ‖obs 0 i t‖≤_ at hhBound
    have hH:0≤HierarchyCentroidAverage.hessianConstant σObs:=by
      dsimp only [HierarchyCentroidAverage.hessianConstant];positivity
    apply hhBound.trans
    apply (mul_le_mul_of_nonneg_left (hCovt.1 0 i).2.2.2
      (div_nonneg hH (mul_pos hτ hd).le)).trans_eq
    change HierarchyCentroidAverage.hessianConstant σObs/(τ*d)*(4*a^2)=_
    rw [show a=d*η from rfl]
    field_simp
  let Qcap:ℝ:=64/σObs^3*(d/τ)*η^2
  have hQAbs (i l:Fin 4) (hli:l≠i):‖Q 0 i l t‖≤Qcap:=by
    have hr:0<σObs*d/16:=div_pos (mul_pos hObs hd) (by norm_num)
    have hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (b 0 l t) (σObs*d/16)→μ 0 j l t x=0:=by
      filter_upwards [hLocal0 l] with x hx hout
      apply hx
      exact fun hin=>hout (Metric.closedBall_subset_ball (by linarith only [mul_pos hObs hd]) hin)
    have hh:=PointwiseClusterReplacement.canonical_centroid_error (hP 0 l).1 (hP 0 l).2.1
      (hP 0 l).2.2.1 (hP 0 l).2.2.2.1 hr (mul_pos hObs hd)
      (by linarith only [mul_pos hObs hd]:σObs*d/16≤σObs*d/4) hs
      (by rw [norm_sub_rev];exact hSep i l hli)
    have hQ:Q 0 i l t=(Γ l) • (canonicalVelocity (μ 0 j l t) (b 0 i t)-kernel (b 0 i t-b 0 l t)):=by
      dsimp only [Q]
      rw [CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply,smul_sub]
    rw [hQ,norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg (Γ l))).trans
    rw [←mul_assoc]
    apply (mul_le_mul_of_nonneg_left (hCovt.1 0 l).2.2.2
      (mul_nonneg (abs_nonneg (Γ l)) (by positivity:0≤16/(σObs*d)^3))).trans_eq
    dsimp only [Γ,Qcap]
    rw [abs_mul,abs_of_pos hΓp,hε l,mul_one]
    change Scales.Gamma q L j*(16/(σObs*d)^3)*(4*a^2)=64/σObs^3*(d/τ)*η^2
    rw [show a=d*η from rfl,show τ=d^2/Scales.Gamma q L j from rfl]
    field_simp; ring
  have hAbs (i:Fin 4):‖r 0 i t‖≤Cabs*(d/τ)*η^2:=by
    have hId:r 0 i t=obs 0 i t+∑l∈Finset.univ.erase i,Q 0 i l t:=(hRem i).1 0 |>.2
    rw [hId]
    have hs:∑l∈Finset.univ.erase i,‖Q 0 i l t‖≤4*Qcap:=by
      calc
        _≤∑l∈Finset.univ.erase i,Qcap:=Finset.sum_le_sum fun l hl=>hQAbs i l (Finset.mem_erase.mp hl).1
        _≤∑_:Fin 4,Qcap:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset (s:=Finset.univ) (a:=i))
          (fun _ _ _=>by dsimp only [Qcap];positivity)
        _=4*Qcap:=by simp
    apply (norm_add_le _ _).trans
    apply (add_le_add (hObsAbs i) ((norm_sum_le _ _).trans hs)).trans_eq
    dsimp only [Cabs,Qcap]
    ring
  have hCabs:0≤Cabs:=by dsimp only [Cabs,HierarchyCentroidAverage.hessianConstant];positivity
  have hR0:‖fun i:Fin 4=>r 0 i t‖≤Cabs*(d/τ)*η^2:=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hAbs
  refine ⟨hR0,?_⟩
  intro θ0 p hp hpθ hpξ hchart
  let Jac:=fun h=>fderiv ℝ (ForwardChart.forward θ0) (inverseTuple (p h))
  refine ⟨?_,?_⟩
  · intro τObs hτObs
    let E:=fun h:Fin 2=>fun i:Fin 4=>(τObs/d) • r h i t
    have hE0:‖E 0‖≤Cabs*(τObs/τ)*η^2:=by
      change ‖(τObs/d) • (fun i:Fin 4=>r 0 i t)‖≤_
      rw [norm_smul,Real.norm_of_nonneg (div_pos hτObs hd).le]
      apply (mul_le_mul_of_nonneg_left hR0 (div_pos hτObs hd).le).trans_eq
      calc
        (τObs/d)*(Cabs*(d/τ)*η^2)=Cabs*((τObs/d)*(d/τ))*η^2:=by ac_rfl
        _=Cabs*(τObs/τ)*η^2:=by rw [div_mul_div_cancel₀ hd.ne']
    have hAction:=hChart θ0 (p 1) (p 0) (E 1) (E 0) (hp 1) (hp 0) (hpθ 1) (hpθ 0) (hpξ 1) (hpξ 0)
    have hDiff (F:Fin 4→ℝ) (hF:∀i,‖r 0 i t-r 1 i t‖≤F i):
        ‖E 1-E 0‖≤(τObs/d)*(∑i,F i):=by
      have hFn (i:Fin 4):0≤F i:=(norm_nonneg _).trans (hF i)
      have hRF:‖(fun i:Fin 4=>r 0 i t)-(fun i:Fin 4=>r 1 i t)‖≤∑i,F i:=by
        apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _=>hFn i)).mpr
        intro i
        change ‖r 0 i t-r 1 i t‖≤_
        exact (hF i).trans (Finset.single_le_sum (fun i _=>hFn i) (Finset.mem_univ i))
      rw [norm_sub_rev (E 1) (E 0)]
      change ‖(τObs/d) • (fun i:Fin 4=>r 0 i t)-(τObs/d) • (fun i:Fin 4=>r 1 i t)‖≤_
      rw [←smul_sub,norm_smul,Real.norm_of_nonneg (div_pos hτObs hd).le]
      exact mul_le_mul_of_nonneg_left hRF (div_pos hτObs hd).le
    have hBound (F:Fin 4→ℝ) (hF:∀i,‖r 0 i t-r 1 i t‖≤F i):
        ‖Jac 1 (CenteredChart.axesCLM (E 1))-Jac 0 (CenteredChart.axesCLM (E 0))‖≤
        Cchart*((τObs/d)*(∑i,F i)+Cabs*(τObs/τ)*η^2*‖p 1-p 0‖):=by
      apply hAction.trans
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hCchart)
      exact (add_le_add (hDiff F hF) (mul_le_mul_of_nonneg_left hE0 (norm_nonneg _))).trans_eq
        (by ac_rfl)
    exact ⟨hBound (fun i=>L96 i t) (fun i=>(hRem i).2.1),
      hBound (fun i=>L384 i t) (fun i=>(hRem i).2.2.1)⟩
  · intro htO h
    have hD (i:Fin 4):HasDerivAt (fun s=>y h s i)
        (d⁻¹ • (remote h t (b h i t)+point h i t+r h i t)) t:=
      ((hRem i).2.2.2 htO h).1.const_smul d⁻¹
    have hDy:HasDerivAt (y h) (fun i=>d⁻¹ • (remote h t (b h i t)+point h i t+r h i t)) t:=
      hasDerivAt_pi.mpr hD
    have hDom:CenteredChart.axesCLM (y h t)∈ForwardChart.domain θ0:=by
      rw [hchart h]
      exact LocalChart.physical_subset_forwardDomain θ0
        (LocalChart.inverseTuple_mem_physicalDomain θ0 (p h)
          (LocalChart.source_box_mem_parameterDomain θ0 (p h) (hp h) (hpθ h)))
    have hJet:=((ForwardChart.contDiffAt_forward θ0 _ hDom).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt t hDy)
    rw [hchart h] at hJet
    apply hJet.congr_deriv
    simp only [smul_add]
    change Jac h (CenteredChart.axesCLM
      ((fun i=>d⁻¹ • remote h t (b h i t))+(fun i=>d⁻¹ • point h i t)+(fun i=>d⁻¹ • r h i t)))=_
    simp only [map_add]
    rw [add_comm (Jac h (CenteredChart.axesCLM (fun i=>d⁻¹ • remote h t (b h i t))))
      (Jac h (CenteredChart.axesCLM (fun i=>d⁻¹ • point h i t)))]

end EulerLean.Patch.HierarchyMatchedLowerProjectedPatchC1
