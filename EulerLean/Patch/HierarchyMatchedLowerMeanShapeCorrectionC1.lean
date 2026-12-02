import EulerLean.Patch.HierarchyMatchedLowerMeanBallDerivativesC1
import EulerLean.Patch.UnsignedConfigurationTaylorDifference
import EulerLean.Patch.SourceChartPhysicalRadiusC1

/-!
# Actual unsigned observing-shape correction for matched signed sources

Source printed51: original transport supplies current Top, then genuine
physical and normalized first moments precede the source-box radius2d.
The SAME selected donor graphs supply actual whole-ball C2/Hessians.
The unsigned Taylor comparison retains d_k squared and the QUIET
squared-position weight; no desired radius or derivative bound is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanShapeCorrectionC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyAlignedPositions Vortex FullChartSmooth
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-- OUTPUT only: actual moments, receiving radii and unsigned quadratic correction. -/
def MeanShapeCorrectionData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let b:=fun h j l t=>CorrectedEnergyStatic.center (μ h j l t)
  let c:=fun h j t=>HierarchyAlignedPositions.center (fun h j l=>b h j l t) h j
  let Y:=fun h j t=>normalizedPosition q L (fun h j l=>b h j l t) h j
  let Cc:=fun j t=>‖alignedCenterDifference L (fun h j l=>b h j l t) n j‖
  let Dy:=fun j l t=>‖Y 0 j t l-Y 1 j t l‖
  let F:=fun h j l t=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  ∀j:Fin n,∀k:ℕ,k≤n→k≠j→∀t∈Icc (0:ℝ) T,t/Scales.tau q L j≤τStar→
    ∀p:Fin 2→Parameters,(∀h,(p h).1∈smallSaddleBox)→
    (∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))=
      inverseTuple (p h))→
    let ell:=max (Scales.R L k) (Scales.R L j)/2
    let E:=fun h l=>SourceRigidResidual.mean (fun i=>F h j l t (b h k i t))-F h j l t (c h k t)
    (∀h i,Integrable (fun x:Plane=>μ h k i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L k) 1 (μ h k i t) x • x) volume ∧
      center (density (Scales.d q L k) 1 (μ h k i t))=(Scales.d q L k)⁻¹ • b h k i t) ∧
    (∀h i,‖Y h k t i‖≤2) ∧
    ∀l:Fin 4,(∀h,E h l=SourceRigidResidual.mean (fun i=>
      F h j l t (b h k i t)-F h j l t (c h k t)-
      fderiv ℝ (F h j l t) (c h k t) (b h k i t-c h k t))) ∧
      ‖E 1 l-E 0 l‖≤(2*Scales.Gamma q L j/ell^3)*(Scales.d q L k)^2*2*
        ‖Y 1 k t-Y 0 k t‖+
        (Scales.Gamma q L j*((96/ell^4)*
          (Scales.R L k*Cc k t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
          (8448*(Scales.a q L j)^2/ell^5)*D j l t))*
          (Scales.d q L k)^2*(∑i:Fin 4,‖Y 0 k t i‖^2)/4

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
        (∀j:Fin n,ProjectedPatchData q L T κ Λ R M C σObs τStar Cchart N ε μ j (G j)) ∧
        (∀j:Fin n,ObserverIncrementData q L T κ Λ τStar ε μ j (G j)) ∧
        MeanIncrementData q L T κ Λ τStar ε μ n G ∧
        MeanPointData q L T κ Λ τStar ε μ n G ∧
        MeanBallDerivativeData q L T κ Λ τStar ε μ n G ∧
        MeanShapeCorrectionData q L T κ Λ τStar ε μ n G  :=by
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerMeanBallDerivativesC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Yflow hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,hBall⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,hBall,?_⟩
  dsimp only [MeanShapeCorrectionData]
  intro j k hkn hkj t ht hClock p hp hξ hChart
  let b:=fun h m i=>CorrectedEnergyStatic.center (μ h m i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h k
  let y:=fun h=>normalizedPosition q L b h k
  let F:=fun h l=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let ell:=max (Scales.R L k) (Scales.R L j)/2
  have htH:∀h,t∈Icc (0:ℝ) (H h):=fun h=>⟨ht.1,ht.2.trans (hTH h)⟩
  have hkN:∀h,k≤N h:=fun h=>hkn.trans (hnN h)
  have hCurrent (h:Fin 2) (i:Fin 4):MemLp (μ h k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h k (hkN h) i) (hTop h k (hkN h) i) t (htH h)).1
  have hA (h:Fin 2):|(p h).1.1-1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).1.1,(hp h).1.2]
  have hU (h:Fin 2):|(p h).1.2.1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).2.1.1,(hp h).2.1.2]
  have hV (h:Fin 2):|(p h).1.2.2|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).2.2.1,(hp h).2.2.2]
  have hRadius (h:Fin 2):=
    SourceChartPhysicalRadiusC1.bound_at (Scales.d_pos q L k) (μ h k · t) (hCurrent h)
      (fun _=>TransportedCanonicalReference.reference (H h) (Ω h) t+(Scales.R L k:Plane))
      (fun _=>δ*Scales.R L k) (fun i=>hcarrier h t ht k (hkN h) i)
      (hA h) (hU h) (hV h) (hξ h) (hChart h)
  have hy (h:Fin 2) (i:Fin 4):‖y h i‖≤2:=by
    have hh:‖b h k i-c h‖≤2*Scales.d q L k:=(hRadius h).2 i
    change ‖(Scales.d q L k)⁻¹ • (b h k i-c h)‖≤2
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L k).le)]
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Scales.d_pos q L k).le)).trans_eq (by
      field_simp [(Scales.d_pos q L k).ne'])
  refine ⟨fun h i=>(hRadius h).1 i,hy,?_⟩
  intro l
  have hData:=hBall j k hkn hkj t ht hClock
  let Hdelta:=Scales.Gamma q L j*((96/ell^4)*
    (Scales.R L k*‖alignedCenterDifference L b n k‖+
      Scales.R L j*‖alignedCenterDifference L b n j‖+
      Scales.d q L j*‖normalizedPosition q L b 0 j l-normalizedPosition q L b 1 j l‖)+
    (8448*(Scales.a q L j)^2/ell^5)*wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2))))
  have hDiff:∀z∈Metric.closedBall (0:Plane) (2*Scales.d q L k),
      ‖fderiv ℝ (fderiv ℝ (F 1 l)) (c 1+z)-fderiv ℝ (fderiv ℝ (F 0 l)) (c 0+z)‖≤Hdelta:=by
    intro z hz
    rw [norm_sub_rev]
    exact hData.2 l z hz
  have hD0:0≤Hdelta:=(norm_nonneg _).trans (hDiff 0 (Metric.mem_closedBall.mpr (by
    simpa only [dist_self] using (mul_pos (by norm_num : (0:ℝ)<2) (Scales.d_pos q L k)).le)))
  have hell:0<ell:=half_pos ((Scales.R_pos L j).trans_le (le_max_right _ _))
  have hTaylor:=UnsignedConfigurationTaylorDifference.difference (Scales.d_pos q L k)
    (show (0:ℝ)≤2 by norm_num) (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (Scales.Gamma_pos q L j).le) (pow_nonneg hell.le 3)) hD0
    (fun h=>b h k) (fun h=>F h l) hy
    (fun h x hx=>(hData.1 l h x (by simpa only [mul_comm (Scales.d q L k) 2,HierarchyAlignedPositions.center,b] using hx)).1)
    (fun x hx=>(hData.1 l 1 x (by simpa only [mul_comm (Scales.d q L k) 2,HierarchyAlignedPositions.center,b] using hx)).2)
    (fun z hz=>hDiff z (by simpa only [mul_comm (Scales.d q L k) 2] using hz))
  exact hTaylor

end EulerLean.Patch.HierarchyMatchedLowerMeanShapeCorrectionC1
