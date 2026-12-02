import EulerLean.Patch.HierarchyMatchedLowerPhasePatchC1
import EulerLean.Vortex.SourceConfigurationDifference
import EulerLean.Scales.SourceEtaSmall

/-! Actual SAME-graph coordinate comparison, printed46--48. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerCoordinateComparisonC1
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

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 FullChartSmooth ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

/-- OUTPUT only: actual centered density configurations and their coordinate maximum. -/
def CoordinateComparisonData (q L T κ Λ τStar Cy:ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    (∀h (j:Fin n) i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    ∀p:Fin 2→Fin n→FullChartSmooth.Parameters,
      (∀h j,(p h j).1∈smallSaddleBox)→(∀h j,‖(p h j).2.2‖≤1/16)→
      (∀h (j:Fin n),CenteredChart.axesCLM
        (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (p h j))→
      let b:=fun h j i=>center (μ h j i t)
      let Y:=fun h (j:Fin n)=>HierarchyAlignedPositions.normalizedPosition q L b h j
      let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
      let Dy:=fun (j:Fin n) i=>‖Y 0 j i-Y 1 j i‖
      let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
        (coefficients (weight (κ/4) 1)
          (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
           G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
      let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑i:Fin 4,Dy j i)+
        (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i)
      let X:=fun j:Fin n=>Cc j+(∑i:Fin 4,Dy j i)+(∑i:Fin 4,D j i)
      let row:=fun j:Fin n=>max (Real.toNNReal (Cc j))
        (max (Real.toNNReal ‖p 1 j-p 0 j‖)
          ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
      let Ecoord:ℝ:=((Finset.univ:Finset (Fin n)).sup row:NNReal)
      let Egraph:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):NNReal)
      let Eweighted:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
      (∀h j,Y h j=FullChartSmooth.inverseConfiguration (p h j)) ∧
      (∀j,‖Y 0 j-Y 1 j‖≤Cy*‖p 1 j-p 0 j‖) ∧
      (∀j i,Dy j i≤Cy*‖p 1 j-p 0 j‖) ∧
      (∀j,(∑i:Fin 4,Dy j i)≤4*Cy*‖p 1 j-p 0 j‖) ∧
      (∀j i,0≤D j i ∧ D j i≤Ecoord) ∧
      (∀j,Cc j≤Ecoord ∧ ‖p 1 j-p 0 j‖≤Ecoord) ∧
      Egraph≤(5+4*Cy)*Ecoord ∧ Eweighted≤Egraph ∧ 0≤Ecoord ∧ (n=0→Ecoord=0)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cy:ℝ,1≤Cy ∧ ∃Cphase:ℝ,0<Cphase ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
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
        ((∀(j:Fin n)(l:Fin 4),DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R)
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
        CenteredPositionData q L T κ Λ R M C σObs τStar N ε μ n G ∧
        AlignedCenterData cGap q L T κ Λ R M C σObs τStar Cp N ε μ n G ∧
        LowerPhaseProjectionData q L T κ Λ τStar Cphase ε μ n G ∧
        ∀j:Fin n,PhasePatchData q L T κ Λ R M C σObs τStar Cpatch N ε μ j (G j)) ∧
        CoordinateComparisonData q L T κ Λ τStar Cy μ n G :=by
  obtain ⟨Cy,hCy,hCoord⟩:=SourceConfigurationDifference.exists_bound
  obtain ⟨Cphase,hCphase,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,hChoose⟩:=
    HierarchyMatchedLowerPhasePatchC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cy,hCy,Cphase,hCphase,Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 Xf Yf hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hG⟩:=hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hG,?_⟩
  dsimp only [CoordinateComparisonData]
  intro t ht hNative
  have hMom (h:Fin 2) (j:Fin n) (i:Fin 4):
      Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t):=by
    have hj:((j:ℕ)≤N h):=(Nat.le_of_lt j.isLt).trans (hnN h)
    exact SourceProbabilityMoments.centroid (Scales.d_pos q L j)
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow h) (htr h j hj i)
        (hTop h j hj i) t ⟨ht.1,ht.2.trans (hTH h)⟩).1 (hcarrier h t ht j hj i)
  refine ⟨hMom,?_⟩
  intro p hp hpξ hActual
  let b:=fun h j i=>center (μ h j i t)
  let Y:=fun h (j:Fin n)=>HierarchyAlignedPositions.normalizedPosition q L b h j
  let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun (j:Fin n) i=>‖Y 0 j i-Y 1 j i‖
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑i:Fin 4,Dy j i)+
    (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i)
  let X:=fun j:Fin n=>Cc j+(∑i:Fin 4,Dy j i)+(∑i:Fin 4,D j i)
  let row:=fun j:Fin n=>max (Real.toNNReal (Cc j))
    (max (Real.toNNReal ‖p 1 j-p 0 j‖)
      ((Finset.univ:Finset (Fin 4)).sup (fun i=>Real.toNNReal (D j i))))
  let Ecoord:ℝ:=((Finset.univ:Finset (Fin n)).sup row:NNReal)
  let Egraph:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):NNReal)
  let Eweighted:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
  have hReconstruct (h:Fin 2) (j:Fin n):Y h j=FullChartSmooth.inverseConfiguration (p h j):=by
    let y:=fun i=>center (density (Scales.d q L j) 1 (μ h j i t))
    have hScaled (i:Fin 4):y i=(Scales.d q L j)⁻¹ • b h j i:=(hMom h j i).2.2
    have hMean:Vortex.centroid (y 0) (y 1) (y 2) (y 3)=
        (Scales.d q L j)⁻¹ • HierarchyAlignedPositions.center b h j:=by
      simp only [hScaled,HierarchyAlignedPositions.center,SourceRigidResidual.mean,
        Vortex.centroid,←smul_add,smul_div_assoc]
    have hRec:=OffsetErrors.configuration_reconstruction y
    have hChart:CenteredChart.axesCLM y=FullChartSmooth.inverseTuple (p h j):=hActual h j
    rw [hChart] at hRec
    funext i
    have hi:=congrFun hRec i
    change Vortex.centroid (y 0) (y 1) (y 2) (y 3)+
      FullChartSmooth.inverseConfiguration (p h j) i=y i at hi
    have hY:Y h j i=y i-Vortex.centroid (y 0) (y 1) (y 2) (y 3):=by
      rw [hMean,hScaled]
      exact smul_sub _ _ _
    rw [hY]
    exact sub_eq_iff_eq_add.mpr (hi.symm.trans (add_comm _ _))
  have hPi (j:Fin n):‖Y 0 j-Y 1 j‖≤Cy*‖p 1 j-p 0 j‖:=by
    rw [hReconstruct 0 j,hReconstruct 1 j]
    have hh:=hCoord (p 0 j) (p 1 j) (hp 0 j) (hp 1 j) (hpξ 0 j) (hpξ 1 j)
    rwa [norm_sub_rev (p 0 j) (p 1 j)] at hh
  have hPoint (j:Fin n) (i:Fin 4):Dy j i≤Cy*‖p 1 j-p 0 j‖:=
    (norm_le_pi_norm (Y 0 j-Y 1 j) i).trans (hPi j)
  have hSum (j:Fin n):(∑i:Fin 4,Dy j i)≤4*Cy*‖p 1 j-p 0 j‖:=by
    calc
      _≤∑i:Fin 4,Cy*‖p 1 j-p 0 j‖:=Finset.sum_le_sum (fun i _=>hPoint j i)
      _=4*Cy*‖p 1 j-p 0 j‖:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have hD0 (j:Fin n) (i:Fin 4):0≤D j i:=
    tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
  have hRow (j:Fin n):row j≤(Finset.univ:Finset (Fin n)).sup row:=
    Finset.le_sup (Finset.mem_univ j)
  have hCc (j:Fin n):Cc j≤Ecoord:=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (hRow j)))
  have hDP (j:Fin n):‖p 1 j-p 0 j‖≤Ecoord:=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
      (((le_max_left _ _).trans (le_max_right _ _)).trans (hRow j)))
  have hD (j:Fin n) (i:Fin 4):D j i≤Ecoord:=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
      (((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (hRow j))))
  have hCy0:0≤Cy:=(by norm_num: (0:ℝ)≤1).trans hCy
  have hE0:0≤Ecoord:=NNReal.coe_nonneg _
  have hSumD (j:Fin n):(∑i:Fin 4,D j i)≤4*Ecoord:=by
    calc
      _≤∑i:Fin 4,Ecoord:=Finset.sum_le_sum (fun i _=>hD j i)
      _=4*Ecoord:=by simp
  have hX (j:Fin n):X j≤(5+4*Cy)*Ecoord:=by
    calc
      _≤Ecoord+4*Cy*Ecoord+4*Ecoord:=add_le_add
        (add_le_add (hCc j) ((hSum j).trans
          (mul_le_mul_of_nonneg_left (hDP j) (mul_nonneg (by norm_num) hCy0)))) (hSumD j)
      _=(5+4*Cy)*Ecoord:=by ring
  have hGraph:Egraph≤(5+4*Cy)*Ecoord:=by
    have hh:(Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j))≤
        Real.toNNReal ((5+4*Cy)*Ecoord):=Finset.sup_le (fun j _=>Real.toNNReal_mono (hX j))
    have hK:0≤5+4*Cy:=add_nonneg (by norm_num) (mul_nonneg (by norm_num) hCy0)
    simpa only [Real.coe_toNNReal _ (mul_nonneg hK hE0)] using NNReal.coe_le_coe.mpr hh
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hRatios (j:Fin n):Scales.positionRatio q L j≤1 ∧ (Scales.a q L j/Scales.R L j)^2≤1:=by
    have hpj:Scales.positionRatio q L j≤1:=
      (Scales.positionRatio_le_one_eighth hq hL j).trans (by norm_num)
    have hEta:Scales.eta q L j≤1:=
      (Scales.SourceEtaSmall.eta_le_etaStar hq hL0 j).trans (Scales.etaStar_le_one hq hL0)
    have ha:Scales.a q L j≤Scales.d q L j:=mul_le_of_le_one_right (Scales.d_pos q L j).le hEta
    have hAR:Scales.a q L j/Scales.R L j≤1:=
      (div_le_div_of_nonneg_right ha (Scales.R_pos L j).le).trans hpj
    have hAR0:0≤Scales.a q L j/Scales.R L j:=div_nonneg (Scales.a_pos q L j).le (Scales.R_pos L j).le
    refine ⟨hpj,?_⟩
    simpa only [one_pow] using pow_le_pow_left₀ hAR0 hAR 2
  have heX (j:Fin n):e j≤X j:=by
    have hSY:0≤∑i:Fin 4,Dy j i:=Finset.sum_nonneg (fun i _=>norm_nonneg _)
    have hSD:0≤∑i:Fin 4,D j i:=Finset.sum_nonneg (fun i _=>hD0 j i)
    exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left hSY (hRatios j).1))
      (mul_le_of_le_one_left hSD (hRatios j).2)
  have hWeighted:Eweighted≤Egraph:=by
    have hh:(Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j))≤
        (Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):=
      Finset.sup_le (fun j _=>(Real.toNNReal_mono (heX j)).trans
        (Finset.le_sup (f:=fun j:Fin n=>Real.toNNReal (X j)) (Finset.mem_univ j)))
    exact NNReal.coe_le_coe.mpr hh
  refine ⟨hReconstruct,hPi,hPoint,hSum,fun j i=>⟨hD0 j i,hD j i⟩,
    fun j=>⟨hCc j,hDP j⟩,hGraph,hWeighted,hE0,?_⟩
  intro hn
  subst n
  simp only [Finset.univ_eq_empty,Finset.sup_empty]
  rfl

end EulerLean.Patch.HierarchyMatchedLowerCoordinateComparisonC1
