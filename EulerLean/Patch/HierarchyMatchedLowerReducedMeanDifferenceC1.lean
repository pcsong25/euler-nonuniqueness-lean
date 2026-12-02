import EulerLean.Patch.HierarchyMatchedLowerMeanPointRemainderC1
import EulerLean.Patch.SourcePhysicalPointMeanDifference

/-!
# Reduced actual mean differences for the SAME original graph family

Source printed50,(5.16). ONE parent chooses the SAME graphs and retains
ALL original outputs. The reduced mean is the actual mean derivative
minus the actual remote velocity averaged at its four centroids. Its
exact point-field plus FULL mean-remainder split precedes comparison.
Only the genuine point-mean term uses the quiet offset times the shape
change. No phase, original clock, donor graph or remainder is retuned.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerReducedMeanDifferenceC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 Vortex
open scoped ENNReal Topology

/-- OUTPUT only: actual reduced mean, its full point/remainder split and native-clock bound. -/
def ReducedMeanDifferenceData (q L T κ Λ R M C σObs τStar Cp:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n j:ℕ)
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
  let Rmean:=fun h t=>SourceRigidResidual.mean (fun i=>r h i t)
  let c:=fun h s=>SourceRigidResidual.mean (fun i=>centroid (μ h j i) s)
  let w:=fun h t=>deriv (c h) t-SourceRigidResidual.mean (fun i=>remote h t (b h i t))
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  ε=ConfigurationField.strength→∀t∈Ioo (0:ℝ) T,t/τ≤τStar→
    ∀p:Fin 2→FullChartSmooth.Parameters,
    (∀h,(p h).1∈smallSaddleBox)→(∀h,‖(p h).2.2‖≤1/16)→
    (∀h,CenteredChart.axesCLM (fun i=>center (density d 1 (μ h j i t)))=
      FullChartSmooth.inverseTuple (p h))→
    (∀h,w h t=SourceRigidResidual.mean (fun i=>point h i t)+Rmean h t) ∧
    (Scales.tau q L n/Scales.R L j)*‖w 0 t-w 1 t‖≤
      Cp*((Scales.tau q L n/τ)*(d/Scales.R L j))*
        (‖(p 1).2.2-(p 0).2.2‖+‖(p 0).2.2‖*
          ‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
            SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)+
      (Scales.tau q L n/Scales.R L j)*(((∑i:Fin 4,B i t)+
        ∑i:Fin 4,∑l∈Finset.univ.erase i,|Γ l| *
          ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t))/4)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧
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
        ∀k:Fin n,ReducedMeanDifferenceData q L T κ Λ R M C σObs τStar Cp N ε μ n k (G k)  :=by
  obtain ⟨Cp,hCp,hPointBound⟩:=SourcePhysicalPointMeanDifference.exists_bound
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerMeanPointRemainderC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Yflow hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,?_⟩
  intro j
  dsimp only [ReducedMeanDifferenceData]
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
  let Rmean:=fun h t=>SourceRigidResidual.mean (fun i=>r h i t)
  let c:=fun h s=>SourceRigidResidual.mean (fun i=>centroid (μ h j i) s)
  let w:=fun h t=>deriv (c h) t-SourceRigidResidual.mean (fun i=>remote h t (b h i t))
  intro hSigns t ht hClock p hp hξ hChart
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hjN (h:Fin 2):(j:ℕ)≤N h:=j.isLt.le.trans (hnN h)
  have hCurrent (h:Fin 2) (i:Fin 4):MemLp (μ h j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow h) (htr h j (hjN h) i)
      (hTop h j (hjN h) i) t ⟨ht.1.le,ht.2.le.trans (hTH h)⟩).1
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
    SourceChartPhysicalRadiusC1.bound_at (Scales.d_pos q L j) (μ h j · t) (hCurrent h)
      (fun _=>TransportedCanonicalReference.reference (H h) (Ω h) t+(Scales.R L j:Plane))
      (fun _=>δ*Scales.R L j) (fun i=>hcarrier h t htC j (hjN h) i)
      (hA h) (hU h) (hV h) (hξ h) (hChart h)
  have hPhysicalChart (h:Fin 2):CenteredChart.axesCLM (fun i=>d⁻¹ • b h i t)=
      FullChartSmooth.inverseTuple (p h):=by
    have he:(fun i=>center (density d 1 (μ h j i t)))=(fun i=>d⁻¹ • b h i t):=
      funext (fun i=>(hRadius h).1 i |>.2.2)
    rw [←he]
    exact hChart h
  have hData:=(hMeanRemainder j) t htC hClock
  have hSplit (h:Fin 2):w h t=SourceRigidResidual.mean (fun i=>point h i t)+Rmean h t:=by
    have hJet:HasDerivAt (c h)
        (SourceRigidResidual.mean (fun i=>remote h t (b h i t))+
          SourceRigidResidual.mean (fun i=>point h i t)+Rmean h t) t:=hData.2.2 ht h
    dsimp only [w]
    rw [hJet.deriv,add_assoc,add_sub_cancel_left]
  have hP:(Scales.tau q L n/Scales.R L j)*
      ‖SourceRigidResidual.mean (fun i=>point 0 i t)-SourceRigidResidual.mean (fun i=>point 1 i t)‖≤
      Cp*((Scales.tau q L n/τ)*(d/Scales.R L j))*
        (‖(p 1).2.2-(p 0).2.2‖+‖(p 0).2.2‖*
          ‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
            SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖):=by
    have hh:=hPointBound q L j j n (fun h i=>b h i t) p hp hξ hPhysicalChart
    simpa only [point,Γ,hSigns,norm_sub_rev] using hh
  refine ⟨hSplit,?_⟩
  have hScale:0≤Scales.tau q L n/Scales.R L j:=
    (div_pos (Scales.tau_pos q L n) (Scales.R_pos L j)).le
  calc
    _≤(Scales.tau q L n/Scales.R L j)*
        (‖SourceRigidResidual.mean (fun i=>point 0 i t)-SourceRigidResidual.mean (fun i=>point 1 i t)‖+
          ‖Rmean 0 t-Rmean 1 t‖):=by
      apply mul_le_mul_of_nonneg_left _ hScale
      change ‖w 0 t-w 1 t‖≤_
      rw [hSplit 0,hSplit 1,add_sub_add_comm]
      exact norm_add_le _ _
    _=_:=mul_add _ _ _
    _≤_:=add_le_add hP (mul_le_mul_of_nonneg_left hData.2.1 hScale)

end EulerLean.Patch.HierarchyMatchedLowerReducedMeanDifferenceC1
