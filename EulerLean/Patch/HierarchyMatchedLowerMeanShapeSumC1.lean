import EulerLean.Patch.HierarchyMatchedLowerMeanShapeCorrectionC1

/-!
# The actual signed four-source observing-shape correction

Source printed50--51: ONE original graph family controls all four signed
source fields. Their actual values sum to the literal configuration field.
The UNSIGNED receiving arithmetic mean commutes with this finite source
sum BEFORE norm bounds are added. Original receiver tau_n/R_k is then
applied without changing the native donor graph clock tau_j.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanShapeSumC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyAlignedPositions Vortex FullChartSmooth
open scoped ENNReal Topology

/-- OUTPUT only: literal whole signed-source correction and original-clock bounds. -/
def MeanShapeSumData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let b:=fun h j l t=>CorrectedEnergyStatic.center (μ h j l t)
  let c:=fun h j t=>HierarchyAlignedPositions.center (fun h j l=>b h j l t) h j
  let Y:=fun h j t=>normalizedPosition q L (fun h j l=>b h j l t) h j
  let Cc:=fun j t=>‖alignedCenterDifference L (fun h j l=>b h j l t) n j‖
  let Dy:=fun j l t=>‖Y 0 j t l-Y 1 j t l‖
  let F:=fun h j l t=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun m l=>μ h m l t) j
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
    let e:=fun h l=>SourceRigidResidual.mean (fun i=>F h j l t (b h k i t))-F h j l t (c h k t)
    let E:=fun h=>SourceRigidResidual.mean (fun i=>u h j t (b h k i t))-u h j t (c h k t)
    let Bshape:=(2*Scales.Gamma q L j/ell^3)*(Scales.d q L k)^2*2*‖Y 1 k t-Y 0 k t‖
    let Hdelta:=fun l=>Scales.Gamma q L j*((96/ell^4)*
      (Scales.R L k*Cc k t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
      (8448*(Scales.a q L j)^2/ell^5)*D j l t)
    let B:=4*Bshape+(∑l:Fin 4,Hdelta l)*(Scales.d q L k)^2*(∑i:Fin 4,‖Y 0 k t i‖^2)/4
    (∀h,E h=∑l:Fin 4,e h l) ∧ ‖E 1-E 0‖≤B ∧
      ‖(Scales.tau q L n/Scales.R L k) • (E 1-E 0)‖≤(Scales.tau q L n/Scales.R L k)*B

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
        MeanShapeCorrectionData q L T κ Λ τStar ε μ n G ∧
        MeanShapeSumData q L T κ Λ τStar ε μ n G   :=by
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerMeanShapeCorrectionC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Yflow hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,hBall,hShape⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,hBall,hShape,?_⟩
  dsimp only [MeanShapeSumData]
  intro j k hkn hkj t ht hClock p hp hξ hChart
  let b:=fun h m i=>CorrectedEnergyStatic.center (μ h m i t)
  let c:=fun h m=>HierarchyAlignedPositions.center b h m
  let Y:=fun h m=>normalizedPosition q L b h m
  let F:=fun h l=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let u:=fun h=>HierarchyVelocitySplitting.configuration q L ε (fun m l=>μ h m l t) j
  let e:=fun h l=>SourceRigidResidual.mean (fun i=>F h l (b h k i))-F h l (c h k)
  let E:=fun h=>SourceRigidResidual.mean (fun i=>u h (b h k i))-u h (c h k)
  let ell:=max (Scales.R L k) (Scales.R L j)/2
  let Bshape:=(2*Scales.Gamma q L j/ell^3)*(Scales.d q L k)^2*2*‖Y 1 k-Y 0 k‖
  let Hdelta:=fun l=>Scales.Gamma q L j*((96/ell^4)*
    (Scales.R L k*‖alignedCenterDifference L b n k‖+
      Scales.R L j*‖alignedCenterDifference L b n j‖+
      Scales.d q L j*‖Y 0 j l-Y 1 j l‖)+
    (8448*(Scales.a q L j)^2/ell^5)*wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2))))
  let Jquiet:=∑i:Fin 4,‖Y 0 k i‖^2
  let B:=4*Bshape+(∑l:Fin 4,Hdelta l)*(Scales.d q L k)^2*Jquiet/4
  have hData:=hShape j k hkn hkj t ht hClock p hp hξ hChart
  have hLabel (l:Fin 4):‖e 1 l-e 0 l‖≤Bshape+Hdelta l*(Scales.d q L k)^2*Jquiet/4:=
    (hData.2.2 l).2
  have hu (h:Fin 2) (x:Plane):u h x=∑l:Fin 4,F h l x:=by
    simp only [u,F,HierarchyVelocitySplitting.configuration,CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply]
  have hMean (h:Fin 2):SourceRigidResidual.mean (fun i=>u h (b h k i))=
      ∑l:Fin 4,SourceRigidResidual.mean (fun i=>F h l (b h k i)):=by
    simp_rw [hu]
    simp only [SourceRigidResidual.mean,Vortex.centroid]
    rw [←Finset.sum_div]
    simp only [Finset.sum_add_distrib]
  have hSum (h:Fin 2):E h=∑l:Fin 4,e h l:=by
    dsimp only [E,e]
    rw [hMean,hu,Finset.sum_sub_distrib]
  have hBound:‖E 1-E 0‖≤B:=by
    rw [hSum 1,hSum 0,←Finset.sum_sub_distrib]
    calc
      _≤∑l:Fin 4,‖e 1 l-e 0 l‖:=norm_sum_le _ _
      _≤∑l:Fin 4,(Bshape+Hdelta l*(Scales.d q L k)^2*Jquiet/4):=
        Finset.sum_le_sum (fun l _=>hLabel l)
      _=B:=by
        dsimp only [B]
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_ofNat,←Finset.sum_div,←Finset.sum_mul]
  change (∀h,E h=∑l:Fin 4,e h l) ∧ ‖E 1-E 0‖≤B ∧
    ‖(Scales.tau q L n/Scales.R L k) • (E 1-E 0)‖≤(Scales.tau q L n/Scales.R L k)*B
  refine ⟨hSum,hBound,?_⟩
  have hRate:0≤Scales.tau q L n/Scales.R L k:=
    (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
  rw [norm_smul,Real.norm_of_nonneg hRate]
  exact mul_le_mul_of_nonneg_left hBound hRate

end EulerLean.Patch.HierarchyMatchedLowerMeanShapeSumC1
