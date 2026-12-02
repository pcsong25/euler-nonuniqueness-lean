import EulerLean.Patch.HierarchyMatchedLowerGraphCouplingC1
import EulerLean.Vortex.SourceArcFieldLipschitz
import EulerLean.Patch.HierarchyNthSourceGradientClock
import EulerLean.Patch.HierarchyUpperNeutralNormalizedC1

/-! Actual centered lower-position evolution on the original physical clock.
Source45--51. ONE538/SAME G retains every old output. Whole affine receiver
clearance precedes comparison. This is not the aggregate maximum Dini theorem. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerCenteredPositionC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

/-- OUTPUT only: actual centered vector jets, literal finite increments and coupled bounds. -/
def CenteredPositionData (q L T κ Λ R M C σObs τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let b:=fun h j i u=>center (μ h j i u)
  let c:=fun h j u=>HierarchyAlignedPositions.center (fun h j i=>b h j i u) h j
  let Y:=fun h j u i=>HierarchyAlignedPositions.normalizedPosition q L (fun h j i=>b h j i u) h j i
  ε=ConfigurationField.strength→∀k:Fin n,∀t∈Ioo (0:ℝ) T,
    (∀j:Fin n,t/Scales.tau q L j≤τStar)→
    ∀p:Fin 2→FullChartSmooth.Parameters,(∀h,(p h).1∈smallSaddleBox)→
    (∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))=
      FullChartSmooth.inverseTuple (p h))→
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L k
    let a:=Scales.a q L k
    let ell:=σObs*d/2
    let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L (fun h j i=>b h j i t) n j‖
    let Dy:=fun j i=>‖Y 0 j t i-Y 1 j t i‖
    let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
    let X:=fun j:Fin n=>Cc j+(∑i:Fin 4,Dy j i)+(∑i:Fin 4,D j i)
    let E:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):NNReal)
    let W:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l u)
    let Aki:=fun i=>TranslatedGradientDifference.norm (d*R) (W 0 i) (W 1 i) (b 0 k i) (b 1 k i) t
    let Lki:=fun i=>C*η^2*((d/τ)*M*D k i+d*η^2*Aki i)+
      ∑l∈Finset.univ.erase i,Scales.Gamma q L k*((4224*a^2/ell^3)*D k l+
        (384*a^2/ell^4)*‖(b 0 k i t-b 0 k l t)-(b 1 k i t-b 1 k l t)‖)
    let V:=fun h i=>∫x:Plane,μ h k i t x • W h i t x
    let Z:=fun h i=>d⁻¹ • (V h i-SourceRigidResidual.mean (V h))
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let Vn:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*ConfigurationField.strength i)
      (fun i=>μ h j i t)
    let I:=fun h j=>∫x:Plane,ω h j x • x
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j · t)‖*(‖GeneralPairs.m₁ (b h j · t)-c h j t‖+‖GeneralPairs.d₁ (b h j · t)‖)+
      ‖GeneralPairs.d₂ (b h j · t)‖*(‖GeneralPairs.m₂ (b h j · t)-c h j t‖+‖GeneralPairs.d₂ (b h j · t)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let tail:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖I h j‖)+
      96*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*B h j)
    let ellj:=fun j:Fin n=>max (Scales.R L k) (Scales.R L j)/2
    let dv:=fun i r=>‖(b 0 k i t-b 0 k r t)-(b 1 k i t-b 1 k r t)‖
    let P:=fun (j:Fin n) l r=>‖(b 0 k r t-b 0 j l t)-(b 1 k r t-b 1 j l t)‖
    let cross:=fun i=>(τn/d)/4*∑r:Fin 4,∑j∈Finset.univ.erase k,∑l:Fin 4,
      Scales.Gamma q L j*((4/(ellj j)^2)*dv i r+
        ((16/(ellj j)^3)*(P j l r+dv i r)+(4224*(Scales.a q L j)^2/(ellj j)^4)*D j l)*
          ‖b 0 k i t-b 0 k r t‖)
    (∀h i,Integrable (fun x:Plane=>μ h k i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h k i t) x • x) volume ∧
      center (density d 1 (μ h k i t))=d⁻¹ • b h k i t ∧ ‖Y h k t i‖≤2) ∧
    (∀i:Fin 4,HasDerivAt (fun u=>Y 0 k u i-Y 1 k u i) (Z 0 i-Z 1 i) t) ∧
    (∀i:Fin 4,τn*‖Z 0 i-Z 1 i‖≤(12/σObs^2)*(τn/τ)*‖Y 0 k t-Y 1 k t‖+
      cross i+1536*τn*Scales.h L^Scales.beta q*E+64*Scales.positionRatio q L n^3*Q+
      5632*Scales.eta q L n^2*Vn+4*(tail 0+tail 1)+2*(τn/d)*(∑i:Fin 4,Lki i)) ∧
    (∀i:Fin 4,cross i≤37888*τn*Scales.h L^Scales.beta q*E) ∧
    (∀i:Fin 4,τn*‖Z 0 i-Z 1 i‖≤((12/σObs^2)*(τn/τ)+39424*τn*Scales.h L^Scales.beta q)*E+
      64*Scales.positionRatio q L n^3*Q+5632*Scales.eta q L n^2*Vn+
      4*(tail 0+tail 1)+2*(τn/d)*(∑i:Fin 4,Lki i))

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧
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
        MeanShapeCorrectionData q L T κ Λ τStar ε μ n G ∧
        MeanShapeSumData q L T κ Λ τStar ε μ n G ∧
        (∀j:Fin n,MeanPointRemainderData q L T κ Λ R M C σObs τStar N ε μ j (G j)) ∧
        (∀k:Fin n,ReducedMeanDifferenceData q L T κ Λ R M C σObs τStar Cp N ε μ n k (G k)) ∧
        MeanPointGroupData q L T κ Λ τStar ε μ n G ∧
        (∀k:Fin n,MeanRemainderWeightsData q L T κ Λ R M C σObs τStar N ε μ n k (G k)) ∧
        FullGradientCouplingData q L T κ Λ σObs τStar N ε μ n G ∧
        NeutralTailCouplingData q L T κ Λ σObs τStar N ε μ n G ∧
        CenteredLowerFieldData q L T κ Λ τStar Cproj ε μ n G ∧
        GraphCouplingData q L T κ Λ σObs τStar C N ε μ n G ∧
        GraphMaximumData q L T κ Λ σObs τStar C N ε μ n G  ∧
        CenteredPositionData q L T κ Λ R M C σObs τStar N ε μ n G :=by
  obtain ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerGraphCouplingC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,hMax,?_⟩
  dsimp only [CenteredPositionData]
  intro hSigns k t ht hClock p hp hξ hChart
  let d:=Scales.d q L k
  let τn:=Scales.tau q L n
  let b:=fun h i u=>center (μ h k i u)
  let c:=fun h u=>SourceRigidResidual.mean (fun i=>b h i u)
  let yy:=fun h u i=>d⁻¹ • (b h i u-c h u)
  let W:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l u)
  let v:=fun h i=>∫x:Plane,μ h k i t x • W h i t x
  let z:=fun h i=>d⁻¹ • (v h i-SourceRigidResidual.mean (v h))
  have hd:0<d:=Scales.d_pos q L k
  have hτn:0<τn:=Scales.tau_pos q L n
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hkN (h:Fin 2):(k:ℕ)≤N h:=(Nat.le_of_lt k.isLt).trans (hnN h)
  have hTopNow (h:Fin 2) (i:Fin 4):MemLp (μ h k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow h) (htr h k (hkN h) i)
      (hTop h k (hkN h) i) t ⟨ht.1.le,ht.2.le.trans (hTH h)⟩).1
  have hA (h:Fin 2):|(p h).1.1-1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).1.1,(hp h).1.2]
  have hU (h:Fin 2):|(p h).1.2.1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).2.1.1,(hp h).2.1.2]
  have hV (h:Fin 2):|(p h).1.2.2|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [(hp h).2.2.1,(hp h).2.2.2]
  have hRadius (h:Fin 2):=SourceChartPhysicalRadiusC1.bound_at hd (fun i=>μ h k i t)
    (hTopNow h) (fun i=>b h i t) (fun _=>σ h t k*d/32)
    (fun i=>hLocal h t htC k (hkN h) i) (hA h) (hU h) (hV h) (hξ h) (hChart h)
  have hMom:∀h i,Integrable (fun x:Plane=>μ h k i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h k i t) x • x) volume ∧
      center (density d 1 (μ h k i t))=d⁻¹ • b h i t ∧ ‖yy h t i‖≤2:=by
    intro h i
    refine ⟨((hRadius h).1 i).1,((hRadius h).1 i).2.1,((hRadius h).1 i).2.2,?_⟩
    have hh:‖b h i t-c h t‖≤2*d:=(hRadius h).2 i
    dsimp only [yy]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    have hm:=mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hd.le)
    exact hm.trans_eq (by field_simp)
  have hJet (h:Fin 2) (i:Fin 4):HasDerivAt (b h i) (v h i) t:=by
    have hh:=(((hCentroid k i) t htC (hClock k)).2.2.2 ht h).1
    change HasDerivAt (b h i) (W h i t (b h i t)+(v h i-W h i t (b h i t))) t at hh
    apply hh.congr_deriv
    abel
  have hMeanJet (h:Fin 2):HasDerivAt (c h) (SourceRigidResidual.mean (v h)) t:=by
    have he (w:Plane):w/4=(1/4:ℝ) • w:=by
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
    dsimp only [c,SourceRigidResidual.mean,Vortex.centroid]
    simp_rw [he]
    exact HasDerivAt.const_smul (1/4:ℝ) ((((hJet h 0).add (hJet h 1)).add (hJet h 2)).add (hJet h 3))
  have hYJet (h:Fin 2) (i:Fin 4):HasDerivAt (fun u=>yy h u i) (z h i) t:=by
    exact ((hJet h i).sub (hMeanJet h)).const_smul d⁻¹
  let bb:=fun h j l=>center (μ h j l t)
  let cc:=fun h j=>SourceRigidResidual.mean (bb h j)
  let ellj:=fun j:Fin n=>max (Scales.R L k) (Scales.R L j)/2
  let Fs:=fun h (j:Fin n) l=>canonicalVelocity (fun x=>(Scales.Gamma q L j*ε l)*μ h j l t x)
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let dv:=fun i r=>‖(b 0 i t-b 0 r t)-(b 1 i t-b 1 r t)‖
  let PP:=fun (j:Fin n) l r=>‖(b 0 r t-bb 0 j l)-(b 1 r t-bb 1 j l)‖
  let Blabel:=fun (j:Fin n) l i r=>Scales.Gamma q L j*((4/(ellj j)^2)*dv i r+
    ((16/(ellj j)^3)*(PP j l r+dv i r)+(4224*(Scales.a q L j)^2/(ellj j)^4)*D j l)*
      ‖b 0 i t-b 0 r t‖)
  have hObs1:σObs≤1:=by
    rw [←hMatched 0 t htC k]
    exact hσhi 0 t htC k (hkN 0)
  have hEta1 (j:Fin n):Scales.eta q L j≤1:=by
    have h0:=hη0.2
    have hj:=hη j
    linarith only [h0,hj,hObs1]
  have hFar (j:Fin n):4*Scales.a q L j≤Scales.R L j/2:=by
    have ha:Scales.a q L j≤Scales.d q L j:=by
      exact (mul_le_mul_of_nonneg_left (hEta1 j) (Scales.d_pos q L j).le).trans_eq (mul_one _)
    have hp:=Scales.positionRatio_le_one_eighth hq hL j
    change Scales.d q L j/Scales.R L j≤1/8 at hp
    have hdR:Scales.d q L j≤(1/8)*Scales.R L j:=(div_le_iff₀ (Scales.R_pos L j)).mp hp
    linarith only [ha,hdR]
  let ZZ:=fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t
  have hGeometry:=HierarchySourceMeanBallGapC1.at_time hq hL hδ hδmax hMargin hflow μ μ0 htr
    h1 hTop hpos hmass t (fun h=>⟨ht.1.le,ht.2.le.trans (hTH h)⟩) ZZ
    (fun h j hj i=>hcarrier h t htC j hj i)
  have hMem (h:Fin 2) (i:Fin 4):b h i t∈Metric.closedBall (c h t) (2*d):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (hRadius h).2 i
  have hSegment (h:Fin 2) (i r:Fin 4) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):
      b h r t+s • (b h i t-b h r t)∈Metric.closedBall (c h t) (2*d):=by
    exact (convex_closedBall (c h t) (2*d)).add_smul_mem (hMem h r)
      (by
        have he:b h r t+(b h i t-b h r t)=b h i t:=by abel
        rw [he]
        exact hMem h i) hs
  have hCrossLabel (j:Fin n) (hjk:j≠k) (l i r:Fin 4):
      ‖(Fs 0 j l (b 0 i t)-Fs 0 j l (b 0 r t))-
        (Fs 1 j l (b 1 i t)-Fs 1 j l (b 1 r t))‖≤Blabel j l i r:=by
    have hell:0<ellj j:=half_pos ((Scales.R_pos L k).trans_le (le_max_left _ _))
    have hFar':4*Scales.a q L j≤ellj j:=(hFar j).trans
      (by exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num : (0:ℝ)≤2))
    have hGap (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (h:Fin 2):
        ellj j≤‖b h r t+s • (b h i t-b h r t)-bb h j l‖:=by
      exact ((hGeometry.2.2 k j (Fin.val_ne_of_ne hjk).symm hkN
        (fun h=>(Nat.le_of_lt j.isLt).trans (hnN h)) h _ (hSegment h i r s hs)).1 l)
    have hh:=(hIncrement j) t htC (hClock j) l (ellj j) hell hFar'
      (fun h=>b h i t) (fun h=>b h r t) hGap
    change ‖(Fs 0 j l (b 0 i t)-Fs 0 j l (b 0 r t))-
        (Fs 1 j l (b 1 i t)-Fs 1 j l (b 1 r t))‖≤
      |Scales.Gamma q L j*ε l| *((4/(ellj j)^2)*dv i r+
      ((16/(ellj j)^3)*(PP j l r+dv i r)+(4224*(Scales.a q L j)^2/(ellj j)^4)*D j l)*
        ‖b 0 i t-b 0 r t‖) at hh
    simpa only [Blabel,abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one] using hh
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L bb n j‖
  let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L bb 0 j l-
    HierarchyAlignedPositions.normalizedPosition q L bb 1 j l‖
  let Xerr:=fun j:Fin n=>Cc j+(∑l:Fin 4,Dy j l)+(∑l:Fin 4,D j l)
  let Emax:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (Xerr j)):NNReal)
  have hMaximum:=hMax t htC hClock
  have hE:0≤Emax:=hMaximum.2.1
  have hDnonneg (j:Fin n) (l:Fin 4):0≤D j l:=RegularLogRemainderDifference.wienerNorm_nonneg _ _ _
  have hParts (j:Fin n):Cc j≤Emax ∧ (∑l:Fin 4,Dy j l)≤Emax ∧ (∑l:Fin 4,D j l)≤Emax:=by
    have hh:Xerr j≤Emax:=(hMaximum.1 j).2
    have hDy:0≤∑l:Fin 4,Dy j l:=Finset.sum_nonneg (fun l _=>norm_nonneg _)
    have hD:0≤∑l:Fin 4,D j l:=Finset.sum_nonneg (fun l _=>hDnonneg j l)
    have hCc:0≤Cc j:=norm_nonneg _
    dsimp only [Xerr] at hh
    exact ⟨by linarith only [hh,hDy,hD],by linarith only [hh,hCc,hD],by linarith only [hh,hCc,hDy]⟩
  have hDyE (j:Fin n) (l:Fin 4):Dy j l≤Emax:=
    (Finset.single_le_sum (f:=fun v:Fin 4=>Dy j v) (fun v _=>norm_nonneg _) (Finset.mem_univ l)).trans (hParts j).2.1
  have hDv (i r:Fin 4):dv i r≤d*(Dy k i+Dy k r):=by
    have he:(b 0 i t-b 0 r t)-(b 1 i t-b 1 r t)=
        d • ((yy 0 t i-yy 1 t i)-(yy 0 t r-yy 1 t r)):=by
      dsimp only [yy]
      simp only [smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      module
    dsimp only [dv]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd.le
  have hDv2 (i r:Fin 4):dv i r≤2*d*Emax:=
    (hDv i r).trans ((mul_le_mul_of_nonneg_left (add_le_add (hDyE k i) (hDyE k r)) hd.le).trans_eq (by ring))
  have hLength (i r:Fin 4):‖b 0 i t-b 0 r t‖≤4*d:=by
    have h0:‖b 0 i t-c 0 t‖≤2*d:=(hRadius 0).2 i
    have h1:‖b 0 r t-c 0 t‖≤2*d:=(hRadius 0).2 r
    have hh:=norm_sub_le (b 0 i t-c 0 t) (b 0 r t-c 0 t)
    rw [sub_sub_sub_cancel_right] at hh
    linarith only [h0,h1,hh]
  have hRk (j:Fin n):Scales.R L k≤2*ellj j:=by
    dsimp only [ellj]
    linarith only [le_max_left (Scales.R L k) (Scales.R L j)]
  have hRj (j:Fin n):Scales.R L j≤2*ellj j:=by
    dsimp only [ellj]
    linarith only [le_max_right (Scales.R L k) (Scales.R L j)]
  have hdR (j:Fin n):Scales.d q L j≤Scales.R L j/8:=by
    have hh:=(div_le_iff₀ (Scales.R_pos L j)).mp (Scales.positionRatio_le_one_eighth hq hL j)
    exact hh.trans_eq (by ring)
  have hdk (j:Fin n):d≤ellj j/4:=(hdR k).trans (by linarith only [hRk j])
  have hdj (j:Fin n):Scales.d q L j≤ellj j/4:=(hdR j).trans (by linarith only [hRj j])
  have hRelative5 (j:Fin n) (l i r:Fin 4):PP j l r+dv i r≤5*ellj j*Emax:=by
    have hell:0<ellj j:=half_pos ((Scales.R_pos L k).trans_le (le_max_left _ _))
    have hp:=HierarchyAlignedPositions.norm_pair_difference q L bb n k j r l
    rw [sub_sub_sub_comm] at hp
    change PP j l r≤Scales.R L k*Cc k+Scales.R L j*Cc j+d*Dy k r+Scales.d q L j*Dy j l at hp
    have h1:=mul_le_mul (hRk j) (hParts k).1 (norm_nonneg _) (by positivity : 0≤2*ellj j)
    have h2:=mul_le_mul (hRj j) (hParts j).1 (norm_nonneg _) (by positivity : 0≤2*ellj j)
    have h3:=mul_le_mul (hdk j) (hDyE k r) (norm_nonneg _) (by positivity : 0≤ellj j/4)
    have h4:=mul_le_mul (hdj j) (hDyE j l) (norm_nonneg _) (by positivity : 0≤ellj j/4)
    have h5:=mul_le_mul (hdk j) (add_le_add (hDyE k i) (hDyE k r))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity : 0≤ellj j/4)
    nlinarith only [hp,hDv i r,h1,h2,h3,h4,h5]
  have hScaledLabel (j:Fin n) (l i r:Fin 4):
      (τn/d)*Blabel j l i r≤(τn*Scales.Gamma q L j/(ellj j)^2)*
        (328*Emax+16896*(Scales.a q L j/ellj j)^2*D j l):=by
    have hell:0<ellj j:=half_pos ((Scales.R_pos L k).trans_le (le_max_left _ _))
    have hBB:(16/(ellj j)^3)*(PP j l r+dv i r)+(4224*(Scales.a q L j)^2/(ellj j)^4)*D j l≤
        (16/(ellj j)^3)*(5*ellj j*Emax)+(4224*(Scales.a q L j)^2/(ellj j)^4)*D j l:=
      add_le_add (mul_le_mul_of_nonneg_left (hRelative5 j l i r) (by positivity)) le_rfl
    have hBB0:0≤(16/(ellj j)^3)*(5*ellj j*Emax)+(4224*(Scales.a q L j)^2/(ellj j)^4)*D j l:=by
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) (hDnonneg j l))
    have hBase:Blabel j l i r≤Scales.Gamma q L j*((4/(ellj j)^2)*(2*d*Emax)+
        ((16/(ellj j)^3)*(5*ellj j*Emax)+(4224*(Scales.a q L j)^2/(ellj j)^4)*D j l)*(4*d)):=by
      apply mul_le_mul_of_nonneg_left _ (Scales.Gamma_pos q L j).le
      exact add_le_add (mul_le_mul_of_nonneg_left (hDv2 i r) (by positivity))
        (mul_le_mul hBB (hLength i r) (norm_nonneg _) hBB0)
    have hh:=mul_le_mul_of_nonneg_left hBase (div_nonneg (Scales.tau_pos q L n).le hd.le)
    apply hh.trans_eq
    field_simp [hd.ne',hell.ne']
    ring
  have hSourceSum (j:Fin n) (i r:Fin 4):
      (τn/d)*(∑l:Fin 4,Blabel j l i r)≤2368*τn*(Scales.Gamma q L j/(ellj j)^2)*Emax:=by
    have hΓ:0<Scales.Gamma q L j:=Scales.Gamma_pos q L j
    have hell:0<ellj j:=half_pos ((Scales.R_pos L k).trans_le (le_max_left _ _))
    have hFar':4*Scales.a q L j≤ellj j:=(hFar j).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num : (0:ℝ)≤2))
    have hr:Scales.a q L j/ellj j≤1/4:=(div_le_iff₀ hell).mpr (by linarith only [hFar'])
    have hsq:(Scales.a q L j/ellj j)^2≤1/16:=by
      have hh:=pow_le_pow_left₀ (div_nonneg (Scales.a_pos q L j).le hell.le) hr 2
      norm_num only [div_pow,one_pow,show (4:ℝ)^2=16 by norm_num] at hh
      simpa only [div_pow] using hh
    have hProd:16896*(Scales.a q L j/ellj j)^2*(∑l:Fin 4,D j l)≤1056*Emax:=by
      have hh:=mul_le_mul hsq (hParts j).2.2 (Finset.sum_nonneg (fun l _=>hDnonneg j l))
        (by norm_num : (0:ℝ)≤1/16)
      calc
        _=16896*((Scales.a q L j/ellj j)^2*(∑l:Fin 4,D j l)):=by ring
        _≤16896*((1/16)*Emax):=mul_le_mul_of_nonneg_left hh (by norm_num)
        _=1056*Emax:=by ring
    have hEq:(∑l:Fin 4,(328*Emax+16896*(Scales.a q L j/ellj j)^2*D j l))=
        1312*Emax+16896*(Scales.a q L j/ellj j)^2*(∑l:Fin 4,D j l):=by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←Finset.mul_sum]
      norm_num only [Nat.cast_ofNat]
      ring
    calc
      _=∑l:Fin 4,(τn/d)*Blabel j l i r:=Finset.mul_sum ..
      _≤∑l:Fin 4,(τn*Scales.Gamma q L j/(ellj j)^2)*
          (328*Emax+16896*(Scales.a q L j/ellj j)^2*D j l):=
        Finset.sum_le_sum (fun l _=>hScaledLabel j l i r)
      _=(τn*Scales.Gamma q L j/(ellj j)^2)*
          (1312*Emax+16896*(Scales.a q L j/ellj j)^2*(∑l:Fin 4,D j l)):=by
        rw [←Finset.mul_sum,hEq]
      _≤(τn*Scales.Gamma q L j/(ellj j)^2)*(1312*Emax+1056*Emax):=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hProd) (by positivity)
      _=2368*τn*(Scales.Gamma q L j/(ellj j)^2)*Emax:=by ring
  let w:=fun j:Fin n=>Scales.Gamma q L j/(ellj j)^2
  have hMass:τn*(∑j∈Finset.univ.erase k,w j)≤16*τn*Scales.h L^Scales.beta q:=by
    let f:=fun j:ℕ=>Scales.Gamma q L j/((1/2:ℝ)*max (Scales.R L k) (Scales.R L j))^2
    have hEq:(∑j∈Finset.univ.erase k,w j)=∑j∈(Finset.range n).erase k.val,f j:=by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k),
        Finset.sum_erase_eq_sub (Finset.mem_range.mpr k.isLt)]
      have hWhole:(∑j:Fin n,w j)=∑j∈Finset.range n,f j:=by
        rw [←Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl (fun j _=>by dsimp only [w,f,ellj];congr 1;ring)
      have hk:w k=f k:=by dsimp only [w,f,ellj];congr 1;ring
      rw [hWhole,hk]
    rw [hEq]
    have hh:=HierarchyRelativeCoefficientSums.lower_index_sum hq hL hScale
      (by norm_num:0<(1/2:ℝ)) k.isLt
    norm_num only [one_div,inv_pow,inv_inv,mul_one,show (2:ℝ)^2=4 by norm_num] at hh
    convert hh using 1
  have hLowerSum (i r:Fin 4):(τn/d)*(∑j∈Finset.univ.erase k,∑l:Fin 4,Blabel j l i r)≤
      37888*τn*Scales.h L^Scales.beta q*Emax:=by
    calc
      _=∑j∈Finset.univ.erase k,(τn/d)*(∑l:Fin 4,Blabel j l i r):=Finset.mul_sum ..
      _≤∑j∈Finset.univ.erase k,2368*τn*w j*Emax:=
        Finset.sum_le_sum (fun j _=>hSourceSum j i r)
      _=2368*(τn*(∑j∈Finset.univ.erase k,w j))*Emax:=by
        rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _=>by ring)
      _≤2368*(16*τn*Scales.h L^Scales.beta q)*Emax:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by norm_num)) hE
      _=37888*τn*Scales.h L^Scales.beta q*Emax:=by ring
  let cross:=fun i=>(τn/d)/4*∑r:Fin 4,∑j∈Finset.univ.erase k,∑l:Fin 4,Blabel j l i r
  have hCrossMax (i:Fin 4):cross i≤37888*τn*Scales.h L^Scales.beta q*Emax:=by
    calc
      _=((τn/d)*(∑r:Fin 4,∑j∈Finset.univ.erase k,∑l:Fin 4,Blabel j l i r))/4:=by
        dsimp only [cross]
        ring
      _=(∑r:Fin 4,(τn/d)*(∑j∈Finset.univ.erase k,∑l:Fin 4,Blabel j l i r))/4:=by
        rw [Finset.mul_sum]
      _≤(∑r:Fin 4,37888*τn*Scales.h L^Scales.beta q*Emax)/4:=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _=>hLowerSum i r)) (by norm_num)
      _=37888*τn*Scales.h L^Scales.beta q*Emax:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
  let τ:=Scales.tau q L k
  let Γ:=Scales.Gamma q L k
  have hτ:0<τ:=Scales.tau_pos q L k
  have hΓ:0<Γ:=Scales.Gamma_pos q L k
  have hMeanSum (a:Fin 4→Plane):SourceRigidResidual.mean a=(1/4:ℝ) • ∑i:Fin 4,a i:=by
    simp only [SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,
      Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  let point:=fun h i=>∑l∈Finset.univ.erase i,(Γ*ε l) • kernel (b h i t-b h l t)
  have hPointScale (h:Fin 2) (i:Fin 4):ConfigurationField.field (yy h t) i=(τ/d) • point h i:=by
    rw [ConfigurationField.field_eq_sum_erase,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hk:kernel (yy h t i-yy h t l)=d • kernel (b h i t-b h l t):=by
      have he:yy h t i-yy h t l=d⁻¹ • (b h i t-b h l t):=by
        dsimp only [yy]
        rw [←smul_sub,sub_sub_sub_cancel_right]
      rw [he]
      simpa only [Complex.real_smul,inv_inv] using kernel_real_dilation d⁻¹ (b h i t-b h l t)
    rw [hk,smul_smul,smul_smul,←hSigns]
    congr 1
    dsimp only [τ,Γ,d,Scales.tau]
    field_simp [(Scales.Gamma_pos q L k).ne']
  have hPointGap (h:Fin 2) (i l:Fin 4) (hil:i≠l):σObs≤‖yy h t i-yy h t l‖:=by
    have hg:=hsep h t htC k (hkN h) i l (Finset.mem_erase.mpr ⟨hil.symm,Finset.mem_univ l⟩)
    rw [hMatched h t htC k] at hg
    have he:yy h t i-yy h t l=d⁻¹ • (b h i t-b h l t):=by
      dsimp only [yy]
      rw [←smul_sub,sub_sub_sub_cancel_right]
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact (le_inv_mul_iff₀ hd).mpr (by simpa only [mul_comm,b,d,TransportMoment.centroid,CorrectedEnergyStatic.center] using hg)
  have hPoint (i:Fin 4):τn*‖d⁻¹ • ((point 0 i-SourceRigidResidual.mean (point 0))-
      (point 1 i-SourceRigidResidual.mean (point 1)))‖≤
      (12/σObs^2)*(τn/τ)*‖yy 0 t-yy 1 t‖:=by
    have hs (h:Fin 2):SourceRigidResidual.mean (ConfigurationField.field (yy h t))=
        (τ/d) • SourceRigidResidual.mean (point h):=by
      rw [hMeanSum,hMeanSum]
      simp_rw [hPointScale]
      rw [←Finset.smul_sum,smul_smul,smul_smul]
      congr 1
      ring
    have he:d⁻¹ • ((point 0 i-SourceRigidResidual.mean (point 0))-
        (point 1 i-SourceRigidResidual.mean (point 1)))=
      τ⁻¹ • (SourceArcFieldLipschitz.centeredField (yy 0 t) i-
        SourceArcFieldLipschitz.centeredField (yy 1 t) i):=by
      dsimp only [SourceArcFieldLipschitz.centeredField]
      rw [hPointScale,hPointScale,hs,hs]
      simp only [smul_sub,smul_smul]
      have hh:τ⁻¹*(τ/d)=d⁻¹:=by field_simp
      rw [hh]
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    have hb:=(norm_le_pi_norm (SourceArcFieldLipschitz.centeredField (yy 0 t)-
      SourceArcFieldLipschitz.centeredField (yy 1 t)) i).trans
      (SourceArcFieldLipschitz.centered_difference_bound hObs (yy 0 t) (yy 1 t)
        (hPointGap 0) (hPointGap 1))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
      (inv_nonneg.mpr hτ.le)) hτn.le).trans_eq (by ring)
  let path:=fun h (i r:Fin 4) (s:ℝ)=>b h r t+s • (b h i t-b h r t)
  have hMacroMem (h:Fin 2) (i:Fin 4):
      b h i t∈Metric.closedBall (ZZ h+(Scales.R L k:Plane)) (δ*Scales.R L k):=
    (hGeometry.1 h k (hkN h) i).2.2.2.2.2
  have hPathMacro (h:Fin 2) (i r:Fin 4) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):
      path h i r s∈Metric.closedBall (ZZ h+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    have hp:path h i r s∈Metric.closedBall (ZZ h+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
      apply (convex_closedBall _ _).add_smul_mem (hMacroMem h r) _ hs
      simpa only [add_sub_cancel] using hMacroMem h i
    exact Metric.closedBall_subset_closedBall (by
      have hh:=mul_nonneg hδ (Scales.R_pos L k).le
      linarith only [hh]) hp
  have hEndpointRelative (i:Fin 4):‖(b 0 i t-cc 0 n)-(b 1 i t-cc 1 n)‖≤Scales.R L k*Emax:=by
    have he:(b 0 i t-cc 0 n)-(b 1 i t-cc 1 n)=
        Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L bb n k+
        d • (yy 0 t i-yy 1 t i):=by
      have hh:=HierarchyAlignedPositions.position_difference q L bb n k i
      change b 0 i t-b 1 i t=(cc 0 n-cc 1 n)+
        Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L bb n k+
        d • (yy 0 t i-yy 1 t i) at hh
      rw [sub_sub_sub_comm,hh,add_assoc,add_sub_cancel_left]
    rw [he]
    have hb:‖Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L bb n k+
        d • (yy 0 t i-yy 1 t i)‖≤Scales.R L k*Cc k+d*Dy k i:=by
      simpa only [norm_smul,Real.norm_of_nonneg (Scales.R_pos L k).le,
        Real.norm_of_nonneg hd.le,Cc,Dy,yy,HierarchyAlignedPositions.normalizedPosition,
        HierarchyAlignedPositions.center,c,cc,b,bb,d] using norm_add_le
          (Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L bb n k)
          (d • (yy 0 t i-yy 1 t i))
    have hpk:Scales.positionRatio q L k≤1:=
      (Scales.positionRatio_le_one_eighth hq hL k).trans (by norm_num)
    have hdy:Scales.positionRatio q L k*Dy k i≤∑l:Fin 4,Dy k l:=by
      apply (mul_le_mul_of_nonneg_right hpk (norm_nonneg _)).trans
      simpa only [one_mul] using Finset.single_le_sum (f:=fun l:Fin 4=>Dy k l)
        (fun l _=>norm_nonneg _) (Finset.mem_univ i)
    have hx:Xerr k≤Emax:=(hMaximum.1 k).2
    have hD:0≤∑l:Fin 4,D k l:=Finset.sum_nonneg (fun l _=>hDnonneg k l)
    have hc:Cc k+Scales.positionRatio q L k*Dy k i≤Emax:=by
      dsimp only [Xerr] at hx
      linarith only [hx,hdy,hD]
    apply hb.trans
    calc
      _=Scales.R L k*(Cc k+Scales.positionRatio q L k*Dy k i):=by
        dsimp only [Scales.positionRatio,d]
        field_simp [(Scales.R_pos L k).ne']
      _≤Scales.R L k*Emax:=mul_le_mul_of_nonneg_left hc (Scales.R_pos L k).le
  have hPathRelative (i r:Fin 4) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):
      ‖(path 0 i r s-cc 0 n)-(path 1 i r s-cc 1 n)‖≤Scales.R L k*Emax:=by
    have he:(path 0 i r s-cc 0 n)-(path 1 i r s-cc 1 n)=
        (1-s) • ((b 0 r t-cc 0 n)-(b 1 r t-cc 1 n))+
        s • ((b 0 i t-cc 0 n)-(b 1 i t-cc 1 n)):=by
      dsimp only [path]
      module
    rw [he]
    calc
      _≤(1-s)*‖(b 0 r t-cc 0 n)-(b 1 r t-cc 1 n)‖+
          s*‖(b 0 i t-cc 0 n)-(b 1 i t-cc 1 n)‖:=by
        simpa only [norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
          using norm_add_le ((1-s) • ((b 0 r t-cc 0 n)-(b 1 r t-cc 1 n)))
            (s • ((b 0 i t-cc 0 n)-(b 1 i t-cc 1 n)))
      _≤(1-s)*(Scales.R L k*Emax)+s*(Scales.R L k*Emax):=
        add_le_add (mul_le_mul_of_nonneg_left (hEndpointRelative r) (sub_nonneg.mpr hs.2))
          (mul_le_mul_of_nonneg_left (hEndpointRelative i) hs.1)
      _=Scales.R L k*Emax:=by ring
  let Fn:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength
    (fun j l=>μ h j l t) n
  let Qn:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Vn:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  have hδpos:0<δ:=(half_pos (Scales.h_pos L)).trans_le hMargin
  have hNth (i r:Fin 4) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):=
    HierarchyNthSourceGradientClock.at_time hq hL hScale hδpos hδmax k.isLt
      (fun h=>(hflow h).restrict hT.le (hTH h)) (fun h l=>μ h n l) (fun h l=>μ0 h n l)
      (fun h l=>(htr h n (hnN h) l).restrict (hTH h))
      (fun h=>h1 h n (hnN h)) (fun h=>hTop h n (hnN h))
      (fun h=>hpos h n (hnN h)) (fun h=>hmass h n (hnN h))
      t htC ZZ (fun h=>path h i r s) (fun h=>hcarrier h t htC n (hnN h))
      (fun h=>hPathMacro h i r s hs)
  have hNthGrad (i r:Fin 4) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):
      τn*‖fderiv ℝ (Fn 0) (path 0 i r s)-fderiv ℝ (Fn 1) (path 1 i r s)‖≤
        256*τn*Scales.h L^Scales.beta q*Emax+16*Scales.positionRatio q L n^3*Qn+
          1408*Scales.eta q L n^2*Vn:=by
    have hm (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun l=>μ h n l t)=cc h n:=by
      dsimp only [cc]
      rw [hMeanSum]
      simp only [HierarchyNthSourceGradientClock.mean,one_div,bb]
    have hP:HierarchyNthSourceGradientClock.positionDifference L k (fun l=>μ 0 n l t)
        (fun l=>μ 1 n l t) (path 0 i r s) (path 1 i r s)≤Emax:=by
      dsimp only [HierarchyNthSourceGradientClock.positionDifference]
      rw [hm,hm]
      exact (div_le_iff₀ (Scales.R_pos L k)).mpr ((hPathRelative i r s hs).trans_eq (by ring))
    exact (hNth i r s hs).2.trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP
        (mul_nonneg (mul_nonneg (by norm_num) hτn.le) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)) le_rfl) le_rfl)
  have hNthAbs (i r:Fin 4) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):
      τn*‖fderiv ℝ (Fn 1) (path 1 i r s)‖≤256*τn*Scales.h L^Scales.beta q:=by
    let x:=path 1 i r s
    have hActive (l:Fin 4):∀ᵐy∂(volume:Measure Plane),μ 1 n l t y≠0→Scales.R L k/2≤‖x-y‖:=by
      have hh:=(hGeometry.2.2 k n k.isLt.ne hkN hnN 1 x (hSegment 1 i r s hs)).2 l
      have hR:Scales.R L n≤Scales.R L k:=
        StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le k.isLt.le
      simpa only [max_eq_left hR] using hh
    have hCanon (l:Fin 4):=HierarchyExteriorGradient.canonical_gradient_bound
      (memLp_one_iff_integrable.mp (hGeometry.1 1 n (hnN 1) l).1)
      (hGeometry.1 1 n (hnN 1) l).2.2.1 (hGeometry.1 1 n (hnN 1) l).2.2.2.1
      (half_pos (Scales.R_pos L k)) (hActive l)
    have hD:HasFDerivAt (Fn 1)
        (∑l:Fin 4,(Scales.Gamma q L n*ConfigurationField.strength l) •
          fderiv ℝ (canonicalVelocity (μ 1 n l t)) x) x:=by
      have hh:=HasFDerivAt.sum (fun l (_:l∈Finset.univ)=>
        (hCanon l).2.2.1.differentiableAt.hasFDerivAt.const_smul
          (Scales.Gamma q L n*ConfigurationField.strength l))
      convert! hh using 1
    have hTerm (l:Fin 4):‖(Scales.Gamma q L n*ConfigurationField.strength l) •
        fderiv ℝ (canonicalVelocity (μ 1 n l t)) x‖≤Scales.Gamma q L n*(4/(Scales.R L k)^2):=by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L n)]
      have he:|ConfigurationField.strength l|=1:=by rw [←hSigns];exact hε l
      rw [he,mul_one]
      apply mul_le_mul_of_nonneg_left _ (Scales.Gamma_pos q L n).le
      exact (hCanon l).2.2.2.trans_eq (by field_simp;ring)
    have hnTerm:n∈(Finset.range (n+1)).erase k.val:=
      Finset.mem_erase.mpr ⟨k.isLt.ne.symm,Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
    have hMassN:Scales.Gamma q L n/(Scales.R L k)^2≤4*Scales.h L^Scales.beta q:=by
      have hh:=Finset.single_le_sum (s:=(Finset.range (n+1)).erase k.val)
        (f:=fun j=>Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2)
        (fun j _=>div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _)) hnTerm
      have hR:Scales.R L n≤Scales.R L k:=
        StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le k.isLt.le
      rw [max_eq_left hR] at hh
      exact hh.trans (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hScale k.isLt.le)
    have hB:‖fderiv ℝ (Fn 1) x‖≤64*Scales.h L^Scales.beta q:=by
      rw [hD.fderiv]
      calc
        _≤∑l:Fin 4,‖(Scales.Gamma q L n*ConfigurationField.strength l) •
            fderiv ℝ (canonicalVelocity (μ 1 n l t)) x‖:=norm_sum_le _ _
        _≤∑l:Fin 4,Scales.Gamma q L n*(4/(Scales.R L k)^2):=
          Finset.sum_le_sum (fun l _=>hTerm l)
        _=16*(Scales.Gamma q L n/(Scales.R L k)^2):=by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          ring
        _≤16*(4*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left hMassN (by norm_num)
        _=64*Scales.h L^Scales.beta q:=by ring
    exact (mul_le_mul_of_nonneg_left hB hτn.le).trans (by
      have hh:0≤τn*Scales.h L^Scales.beta q:=mul_nonneg hτn.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      nlinarith only [hh])
  have hNthIncrement (i r:Fin 4):(τn/d)*‖(Fn 0 (b 0 i t)-Fn 0 (b 0 r t))-
      (Fn 1 (b 1 i t)-Fn 1 (b 1 r t))‖≤1536*τn*Scales.h L^Scales.beta q*Emax+
        64*Scales.positionRatio q L n^3*Qn+5632*Scales.eta q L n^2*Vn:=by
    let vv:=fun h=>b h i t-b h r t
    let f:=fun s=>Fn 0 (path 0 i r s)-Fn 1 (path 1 i r s)
    let rate:=fun s=>fderiv ℝ (Fn 0) (path 0 i r s) (vv 0)-
      fderiv ℝ (Fn 1) (path 1 i r s) (vv 1)
    let BB:=256*τn*Scales.h L^Scales.beta q*Emax+16*Scales.positionRatio q L n^3*Qn+
      1408*Scales.eta q L n^2*Vn
    have hQ:0≤Qn:=div_nonneg (Finset.sum_nonneg (fun l _=>norm_nonneg _)) (Scales.d_pos q L n).le
    have hVar (h:Fin 2) (l:Fin 4):0≤variance (μ h n l t):=by
      exact integral_nonneg_of_ae ((hGeometry.1 h n (hnN h) l).2.2.1.mono
        (fun x hx=>mul_nonneg hx (sq_nonneg _)))
    have hV:0≤Vn:=div_nonneg (add_nonneg
      (Finset.sum_nonneg (fun l _=>hVar 0 l)) (Finset.sum_nonneg (fun l _=>hVar 1 l))) (sq_nonneg _)
    have hJetPath (s:ℝ) (hs:s∈Icc (0:ℝ) 1):HasDerivAt f (rate s) s:=by
      have hz (h:Fin 2):HasDerivAt (path h i r) (vv h) s:=by
        simpa only [path,vv,one_smul,id_eq] using!
          (((hasDerivAt_id s).smul_const (vv h)).const_add (b h r t))
      have hh:=(hNth i r s hs).1
      exact (hh.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hz 0)).sub
        (hh.2.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hz 1))
    have hRate (s:ℝ) (hs:s∈Icc (0:ℝ) 1):‖rate s‖≤
        (d/τn)*(1536*τn*Scales.h L^Scales.beta q*Emax+
          64*Scales.positionRatio q L n^3*Qn+5632*Scales.eta q L n^2*Vn):=by
      have he:rate s=(fderiv ℝ (Fn 0) (path 0 i r s)-fderiv ℝ (Fn 1) (path 1 i r s)) (vv 0)+
          fderiv ℝ (Fn 1) (path 1 i r s) (vv 0-vv 1):=by
        simp only [rate,sub_apply,map_sub]
        exact (sub_add_sub_cancel _ _ _).symm
      rw [he]
      have hB0:0≤BB:=(mul_nonneg hτn.le (norm_nonneg _)).trans (hNthGrad i r s hs)
      have hGrad:‖fderiv ℝ (Fn 0) (path 0 i r s)-fderiv ℝ (Fn 1) (path 1 i r s)‖≤BB/τn:=
        (le_div_iff₀ hτn).mpr (by
          have hh:=hNthGrad i r s hs
          change τn*‖fderiv ℝ (Fn 0) (path 0 i r s)-fderiv ℝ (Fn 1) (path 1 i r s)‖≤BB at hh
          linarith only [hh])
      have hAbs:‖fderiv ℝ (Fn 1) (path 1 i r s)‖≤256*Scales.h L^Scales.beta q:=by
        apply (mul_le_mul_iff_left₀ hτn).mp
        nlinarith only [hNthAbs i r s hs]
      calc
        _≤‖fderiv ℝ (Fn 0) (path 0 i r s)-fderiv ℝ (Fn 1) (path 1 i r s)‖*‖vv 0‖+
            ‖fderiv ℝ (Fn 1) (path 1 i r s)‖*‖vv 0-vv 1‖:=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
        _≤(BB/τn)*(4*d)+(256*Scales.h L^Scales.beta q)*(2*d*Emax):=
          add_le_add (mul_le_mul hGrad (hLength i r) (norm_nonneg _) (div_nonneg hB0 hτn.le))
            (mul_le_mul hAbs (hDv2 i r) (norm_nonneg _)
              (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le))
        _=_:=by dsimp only [BB];field_simp;ring
    have hm:=norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s hs=>(hJetPath s hs).hasDerivWithinAt) (fun s hs=>hRate s (Ico_subset_Icc_self hs))
    have hend (h:Fin 2):path h i r 1=b h i t:=by simp only [path,one_smul,add_sub_cancel]
    have hstart (h:Fin 2):path h i r 0=b h r t:=by simp only [path,zero_smul,add_zero]
    change ‖f 1-f 0‖≤_ at hm
    dsimp only [f] at hm
    rw [hend,hend,hstart,hstart,sub_sub_sub_comm] at hm
    exact (mul_le_mul_of_nonneg_left hm (div_pos hτn hd).le).trans_eq (by field_simp)
  let omega:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*ConfigurationField.strength l)
    (fun l=>μ h j l t)
  let impulse:=fun h j=>∫x:Plane,omega h j x • x
  let cost:=fun h j=>‖GeneralPairs.d₁ (bb h j)‖*(‖GeneralPairs.m₁ (bb h j)-cc h j‖+‖GeneralPairs.d₁ (bb h j)‖)+
    ‖GeneralPairs.d₂ (bb h j)‖*(‖GeneralPairs.m₂ (bb h j)-cc h j‖+‖GeneralPairs.d₂ (bb h j)‖)+
    ∑l:Fin 4,variance (μ h j l t)
  let tail:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖impulse h j‖)+
    96*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*cost h j)
  let upper:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ConfigurationField.strength (μ h) t
  have hUpper (h:Fin 2) (i r:Fin 4) (s:ℝ) (hs:s∈Icc (0:ℝ) 1):=
    HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ hδmax k.isLt.le (hflow h) (μ h) (μ0 h)
      (htr h) (h1 h) (hTop h) (hpos h) (hmass h) t ⟨ht.1.le,ht.2.le.trans (hTH h)⟩
      (ZZ h) (path h i r s) (fun j hj l=>hcarrier h t htC j hj l) (hPathMacro h i r s hs)
  have hUpperIncrement (h:Fin 2) (i r:Fin 4):
      (τn/d)*‖upper h (b h i t)-upper h (b h r t)‖≤4*tail h:=by
    let vv:=b h i t-b h r t
    let f:=fun s=>(τn/d) • upper h (path h i r s)
    let rate:=fun s=>(τn/d) • fderiv ℝ (upper h) (path h i r s) vv
    have hLengthH:‖vv‖≤4*d:=by
      have hh:=norm_sub_le (b h i t-c h t) (b h r t-c h t)
      rw [sub_sub_sub_cancel_right] at hh
      have hi:‖b h i t-c h t‖≤2*d:=(hRadius h).2 i
      have hr:‖b h r t-c h t‖≤2*d:=(hRadius h).2 r
      dsimp only [vv]
      linarith only [hi,hr,hh]
    have hRate (s:ℝ) (hs:s∈Icc (0:ℝ) 1):‖rate s‖≤4*tail h:=by
      have hU:τn*‖fderiv ℝ (upper h) (path h i r s)‖≤tail h:=(hUpper h i r s hs).2.2.2.2.1
      have hTail0:0≤tail h:=(mul_nonneg hτn.le (norm_nonneg _)).trans hU
      have hU':‖fderiv ℝ (upper h) (path h i r s)‖≤tail h/τn:=
        (le_div_iff₀ hτn).mpr (by linarith only [hU])
      dsimp only [rate]
      rw [norm_smul,Real.norm_of_nonneg (div_pos hτn hd).le]
      calc
        _≤(τn/d)*(‖fderiv ℝ (upper h) (path h i r s)‖*‖vv‖):=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (div_pos hτn hd).le
        _≤(τn/d)*((tail h/τn)*(4*d)):=
          mul_le_mul_of_nonneg_left (mul_le_mul hU' hLengthH (norm_nonneg _) (div_nonneg hTail0 hτn.le))
            (div_pos hτn hd).le
        _=4*tail h:=by field_simp
    have hJetU (s:ℝ) (hs:s∈Icc (0:ℝ) 1):HasDerivAt f (rate s) s:=by
      obtain ⟨_,_,_,_,_,_,_,_,_,hFD,_,_,_⟩:=(hUpper h i r s hs).1
      have hz:HasDerivAt (path h i r) vv s:=by
        simpa only [path,vv,one_smul,id_eq] using!
          (((hasDerivAt_id s).smul_const vv).const_add (b h r t))
      exact (hFD.differentiableAt.hasFDerivAt.comp_hasDerivAt s hz).const_smul (τn/d)
    have hm:=norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s hs=>(hJetU s hs).hasDerivWithinAt) (fun s hs=>hRate s (Ico_subset_Icc_self hs))
    change ‖f 1-f 0‖≤_ at hm
    simpa only [f,path,one_smul,zero_smul,add_zero,add_sub_cancel,←smul_sub,
      norm_smul,Real.norm_of_nonneg (div_pos hτn hd).le] using hm
  have hUpperDifference (i r:Fin 4):(τn/d)*‖(upper 0 (b 0 i t)-upper 0 (b 0 r t))-
      (upper 1 (b 1 i t)-upper 1 (b 1 r t))‖≤4*(tail 0+tail 1):=by
    calc
      _≤(τn/d)*(‖upper 0 (b 0 i t)-upper 0 (b 0 r t)‖+
          ‖upper 1 (b 1 i t)-upper 1 (b 1 r t)‖):=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (div_pos hτn hd).le
      _=(τn/d)*‖upper 0 (b 0 i t)-upper 0 (b 0 r t)‖+
          (τn/d)*‖upper 1 (b 1 i t)-upper 1 (b 1 r t)‖:=by ring
      _≤4*tail 0+4*tail 1:=add_le_add (hUpperIncrement 0 i r) (hUpperIncrement 1 i r)
      _=4*(tail 0+tail 1):=by ring
  let remote:=fun h=>HierarchyExteriorFiniteGradient.field q L (N h) k ε (fun j l=>μ h j l t)
  let low:=fun h x=>∑j∈Finset.univ.erase k,∑l:Fin 4,Fs h j l x
  have hRemoteSplit (h:Fin 2) (x:Plane):remote h x=low h x+Fn h x+upper h x:=by
    have hh:=HierarchyNonselfGradientSplitC1.nonself_split q L k.isLt (hnN h) (0:Fin 4) ε (μ h) t x
    dsimp only [HierarchyVelocitySplitting.nonself] at hh
    have hn:n-1+1=n:=Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt k.isLt))
    have hLow:HierarchyExteriorFiniteGradient.field q L (n-1) k ε (fun j l=>μ h j l t) x=low h x:=by
      change (∑j∈(Finset.range (n-1+1)).erase k.val,
        ∑l:Fin 4,(Scales.Gamma q L j*ε l) • canonicalVelocity (μ h j l t) x)=_
      rw [hn,Finset.sum_erase_eq_sub (Finset.mem_range.mpr k.isLt)]
      dsimp only [low]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k),←Fin.sum_univ_eq_sum_range]
      have hTerm (j:Fin n):
          (∑l:Fin 4,(Scales.Gamma q L j*ε l) • canonicalVelocity (μ h j l t) x)=
            ∑l:Fin 4,Fs h j l x:=by
        apply Finset.sum_congr rfl
        intro l _
        exact (congrFun (CanonicalHierarchyComponent.canonical_mul (Scales.Gamma q L j*ε l) (μ h j l t)) x).symm
      simp_rw [hTerm]
    rw [hLow] at hh
    have hf:remote h x=low h x+
        HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ h j l t) n x+
        HierarchyNormalizedRemoteSplit.upper q L (N h) n ε (μ h) t x:=by
      apply add_right_cancel (b:=∑l∈Finset.univ.erase (0:Fin 4),
        (Scales.Gamma q L k*ε l) • canonicalVelocity (μ h k l t) x)
      exact hh.trans (by abel)
    simpa only [hSigns,Fn,upper] using hf
  have hLowIncrement (i r:Fin 4):
      ‖(low 0 (b 0 i t)-low 0 (b 0 r t))-(low 1 (b 1 i t)-low 1 (b 1 r t))‖≤
        ∑j∈Finset.univ.erase k,∑l:Fin 4,Blabel j l i r:=by
    have he:(low 0 (b 0 i t)-low 0 (b 0 r t))-(low 1 (b 1 i t)-low 1 (b 1 r t))=
        ∑j∈Finset.univ.erase k,∑l:Fin 4,
          ((Fs 0 j l (b 0 i t)-Fs 0 j l (b 0 r t))-
          (Fs 1 j l (b 1 i t)-Fs 1 j l (b 1 r t))):=by
      simp only [low,Finset.sum_sub_distrib]
    rw [he]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum
      (fun l _=>hCrossLabel j (Finset.mem_erase.mp hj).1 l i r))
  let fine:=1536*τn*Scales.h L^Scales.beta q*Emax+64*Scales.positionRatio q L n^3*Qn+
    5632*Scales.eta q L n^2*Vn+4*(tail 0+tail 1)
  have hFieldShuffle (a b c d e f g h i j k l:Plane):
      ((a+b+c)-(d+e+f))-((g+h+i)-(j+k+l))=
        ((a-d)-(g-j))+((b-e)-(h-k))+((c-f)-(i-l)):=by
    simp only [add_sub_add_comm]
  have hRemoteIncrement (i r:Fin 4):
      (τn/d)*‖(remote 0 (b 0 i t)-remote 0 (b 0 r t))-
        (remote 1 (b 1 i t)-remote 1 (b 1 r t))‖≤
        (τn/d)*(∑j∈Finset.univ.erase k,∑l:Fin 4,Blabel j l i r)+fine:=by
    have he:(remote 0 (b 0 i t)-remote 0 (b 0 r t))-
        (remote 1 (b 1 i t)-remote 1 (b 1 r t))=
        ((low 0 (b 0 i t)-low 0 (b 0 r t))-(low 1 (b 1 i t)-low 1 (b 1 r t)))+
        ((Fn 0 (b 0 i t)-Fn 0 (b 0 r t))-(Fn 1 (b 1 i t)-Fn 1 (b 1 r t)))+
        ((upper 0 (b 0 i t)-upper 0 (b 0 r t))-(upper 1 (b 1 i t)-upper 1 (b 1 r t))):=by
      simp only [hRemoteSplit]
      exact hFieldShuffle _ _ _ _ _ _ _ _ _ _ _ _
    rw [he]
    have hh:‖((low 0 (b 0 i t)-low 0 (b 0 r t))-(low 1 (b 1 i t)-low 1 (b 1 r t)))+
        ((Fn 0 (b 0 i t)-Fn 0 (b 0 r t))-(Fn 1 (b 1 i t)-Fn 1 (b 1 r t)))+
        ((upper 0 (b 0 i t)-upper 0 (b 0 r t))-(upper 1 (b 1 i t)-upper 1 (b 1 r t)))‖≤
        ‖(low 0 (b 0 i t)-low 0 (b 0 r t))-(low 1 (b 1 i t)-low 1 (b 1 r t))‖+
        ‖(Fn 0 (b 0 i t)-Fn 0 (b 0 r t))-(Fn 1 (b 1 i t)-Fn 1 (b 1 r t))‖+
        ‖(upper 0 (b 0 i t)-upper 0 (b 0 r t))-(upper 1 (b 1 i t)-upper 1 (b 1 r t))‖:=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    apply (mul_le_mul_of_nonneg_left hh (div_pos hτn hd).le).trans
    have hl:=mul_le_mul_of_nonneg_left (hLowIncrement i r) (div_pos hτn hd).le
    dsimp only [fine]
    linarith only [hl,hNthIncrement i r,hUpperDifference i r]
  have hCenterInc (a:Fin 4→Plane) (i:Fin 4):
      a i-SourceRigidResidual.mean a=(1/4:ℝ) • ∑r:Fin 4,(a i-a r):=by
    simp only [SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Complex.real_smul,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  have hRemoteCentered (i:Fin 4):τn*‖d⁻¹ •
      ((remote 0 (b 0 i t)-SourceRigidResidual.mean (fun r=>remote 0 (b 0 r t)))-
       (remote 1 (b 1 i t)-SourceRigidResidual.mean (fun r=>remote 1 (b 1 r t))))‖≤cross i+fine:=by
    rw [hCenterInc (fun r=>remote 0 (b 0 r t)) i,
      hCenterInc (fun r=>remote 1 (b 1 r t)) i,←smul_sub,←Finset.sum_sub_distrib]
    simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/4)]
    calc
      _≤(τn*d⁻¹*(1/4))*(∑r:Fin 4,
          ‖(remote 0 (b 0 i t)-remote 0 (b 0 r t))-(remote 1 (b 1 i t)-remote 1 (b 1 r t))‖):=by
        have hs:‖∑r:Fin 4,((remote 0 (b 0 i t)-remote 0 (b 0 r t))-
            (remote 1 (b 1 i t)-remote 1 (b 1 r t)))‖≤∑r:Fin 4,
            ‖(remote 0 (b 0 i t)-remote 0 (b 0 r t))-(remote 1 (b 1 i t)-remote 1 (b 1 r t))‖:=norm_sum_le _ _
        have hh:=mul_le_mul_of_nonneg_left hs (by positivity : 0≤τn*d⁻¹*(1/4))
        simpa only [mul_assoc] using hh
      _=(1/4)*(∑r:Fin 4,(τn/d)*
          ‖(remote 0 (b 0 i t)-remote 0 (b 0 r t))-(remote 1 (b 1 i t)-remote 1 (b 1 r t))‖):=by
        rw [←Finset.mul_sum]
        ring
      _≤(1/4)*(∑r:Fin 4,((τn/d)*(∑j∈Finset.univ.erase k,∑l:Fin 4,Blabel j l i r)+fine)):=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _=>hRemoteIncrement i r)) (by norm_num)
      _=cross i+fine:=by
        simp only [cross,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
  let MM:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let ell:=σObs*d/2
  let aki:=fun i=>TranslatedGradientDifference.norm (d*(σObs/4)) (W 0 i) (W 1 i) (b 0 i) (b 1 i) t
  let LL:=fun i=>C*(Scales.eta q L k)^2*((d/τ)*MM*D k i+d*(Scales.eta q L k)^2*aki i)+
    ∑l∈Finset.univ.erase i,Γ*((4224*(Scales.a q L k)^2/ell^3)*D k l+(384*(Scales.a q L k)^2/ell^4)*dv i l)
  let rem:=fun h i=>v h i-(remote h (b h i t)+point h i)
  have hRemBound (i:Fin 4):‖rem 0 i-rem 1 i‖≤LL i:=by
    have hh:=((hRemainder k) t htC (hClock k) i).2.2.1
    simpa only [rem,remote,point,v,W,LL,MM,ell,aki,D,dv,b,τ,Γ,d,
      abs_mul,abs_of_pos (Scales.Gamma_pos q L k),hε,mul_one] using hh
  have hLL0 (i:Fin 4):0≤LL i:=(norm_nonneg _).trans (hRemBound i)
  have hRemCentered (i:Fin 4):τn*‖d⁻¹ • ((rem 0 i-SourceRigidResidual.mean (rem 0))-
      (rem 1 i-SourceRigidResidual.mean (rem 1)))‖≤2*(τn/d)*(∑i:Fin 4,LL i):=by
    have hMeanDiff:SourceRigidResidual.mean (rem 0)-SourceRigidResidual.mean (rem 1)=
        (1/4:ℝ) • ∑r:Fin 4,(rem 0 r-rem 1 r):=by
      rw [hMeanSum,hMeanSum,←smul_sub]
      exact congrArg (fun x:Plane=>(1/4:ℝ) • x)
        (Finset.sum_sub_distrib (s:=Finset.univ) (f:=rem 0) (g:=rem 1)).symm
    have hMeanNorm:‖SourceRigidResidual.mean (rem 0)-SourceRigidResidual.mean (rem 1)‖≤
        (1/4)*(∑r:Fin 4,LL r):=by
      rw [hMeanDiff,norm_smul,Real.norm_of_nonneg (by norm_num:(0:ℝ)≤1/4)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun r _=>hRemBound r))) (by norm_num)
    have hSingle:LL i≤∑r:Fin 4,LL r:=Finset.single_le_sum (fun r _=>hLL0 r) (Finset.mem_univ i)
    have hAll:0≤∑r:Fin 4,LL r:=Finset.sum_nonneg (fun r _=>hLL0 r)
    rw [sub_sub_sub_comm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    have hb:‖(rem 0 i-rem 1 i)-(SourceRigidResidual.mean (rem 0)-SourceRigidResidual.mean (rem 1))‖≤
        2*(∑r:Fin 4,LL r):=by
      exact (norm_sub_le _ _).trans ((add_le_add (hRemBound i) hMeanNorm).trans (by
        linarith only [hSingle,hAll]))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
      (inv_nonneg.mpr hd.le)) hτn.le).trans_eq (by ring)
  have hRateIdentity (i:Fin 4):z 0 i-z 1 i=
      d⁻¹ • ((point 0 i-SourceRigidResidual.mean (point 0))-(point 1 i-SourceRigidResidual.mean (point 1)))+
      d⁻¹ • ((remote 0 (b 0 i t)-SourceRigidResidual.mean (fun r=>remote 0 (b 0 r t)))-
        (remote 1 (b 1 i t)-SourceRigidResidual.mean (fun r=>remote 1 (b 1 r t))))+
      d⁻¹ • ((rem 0 i-SourceRigidResidual.mean (rem 0))-(rem 1 i-SourceRigidResidual.mean (rem 1))):=by
    simp only [z,rem,SourceRigidResidual.mean,Vortex.centroid]
    simp only [Complex.real_smul,Complex.ofReal_inv]
    ring
  have hMain (i:Fin 4):τn*‖z 0 i-z 1 i‖≤(12/σObs^2)*(τn/τ)*‖yy 0 t-yy 1 t‖+
      cross i+fine+2*(τn/d)*(∑i:Fin 4,LL i):=by
    rw [hRateIdentity]
    calc
      _≤τn*(‖d⁻¹ • ((point 0 i-SourceRigidResidual.mean (point 0))-
            (point 1 i-SourceRigidResidual.mean (point 1)))‖+
          ‖d⁻¹ • ((remote 0 (b 0 i t)-SourceRigidResidual.mean (fun r=>remote 0 (b 0 r t)))-
            (remote 1 (b 1 i t)-SourceRigidResidual.mean (fun r=>remote 1 (b 1 r t))))‖+
          ‖d⁻¹ • ((rem 0 i-SourceRigidResidual.mean (rem 0))-
            (rem 1 i-SourceRigidResidual.mean (rem 1)))‖):=
        mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hτn.le
      _≤_:=by linarith only [hPoint i,hRemoteCentered i,hRemCentered i]
  have hYdiff:‖yy 0 t-yy 1 t‖≤Emax:=by
    apply (pi_norm_le_iff_of_nonneg hE).mpr
    intro i
    exact hDyE k i
  refine ⟨hMom,fun i=>(hYJet 0 i).sub (hYJet 1 i),?_,hCrossMax,?_⟩
  · intro i
    change τn*‖z 0 i-z 1 i‖≤(12/σObs^2)*(τn/τ)*‖yy 0 t-yy 1 t‖+
      cross i+1536*τn*Scales.h L^Scales.beta q*Emax+64*Scales.positionRatio q L n^3*Qn+
      5632*Scales.eta q L n^2*Vn+4*(tail 0+tail 1)+2*(τn/d)*(∑i:Fin 4,LL i)
    simpa only [fine,add_assoc] using hMain i
  · intro i
    change τn*‖z 0 i-z 1 i‖≤((12/σObs^2)*(τn/τ)+39424*τn*Scales.h L^Scales.beta q)*Emax+
      64*Scales.positionRatio q L n^3*Qn+5632*Scales.eta q L n^2*Vn+
      4*(tail 0+tail 1)+2*(τn/d)*(∑i:Fin 4,LL i)
    have hh:=hMain i
    have hp:(12/σObs^2)*(τn/τ)*‖yy 0 t-yy 1 t‖≤(12/σObs^2)*(τn/τ)*Emax:=
      mul_le_mul_of_nonneg_left hYdiff
        (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg σObs)) (div_pos hτn hτ).le)
    dsimp only [fine] at hh
    linarith only [hh,hp,hCrossMax i]


end EulerLean.Patch.HierarchyMatchedLowerCenteredPositionC1
