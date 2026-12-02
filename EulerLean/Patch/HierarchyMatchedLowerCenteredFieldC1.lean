import EulerLean.Patch.HierarchyMatchedLowerNeutralTailCouplingC1
import EulerLean.Vortex.SourceProjectedExteriorDifference

/-! Actual observed-mean lower-field comparison: source52--53,(5.19)--(5.20).
ONE parent, SAME G, original physical-zero ages and both cutoff tails retained.
Whole actual mean-ball geometry and weighted moments precede every field query.
No input derivative/envelope or phase path; no full weighted5.22 closure. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerCenteredFieldC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerMeanRemainderWeightsC1

open HierarchyMatchedLowerFullGradientCouplingC1

open HierarchyMatchedLowerNeutralTailCouplingC1

/-- OUTPUT only: actual centered lower fields, genuine derivatives and projections. -/
def CenteredLowerFieldData (q L T κ Λ τStar Cproj:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let b:=fun h j l=>center (μ h j l t)
    let c:=fun h j=>HierarchyAlignedPositions.center b h j
    let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
    let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
      HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
    let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
    let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      (Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)
    let E:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
    let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
      (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
       67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
    let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
    let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
    (∀h:Fin 2,∀i:Fin 4,Integrable (fun y:Plane=>μ h n i t y • y) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ h n i t) y • y) volume ∧
      center (density d 1 (μ h n i t))=d⁻¹ • b h n i) ∧
    (∀h:Fin 2,F h 0=0) ∧
    (∀h:Fin 2,∀z∈Metric.closedBall (0:Plane) 2,
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤32*τ*Scales.h L^Scales.beta q) ∧
    (∀z∈Metric.closedBall (0:Plane) 2,DifferentiableAt ℝ (F 0-F 1) z ∧
      ‖fderiv ℝ (F 0-F 1) z‖≤B) ∧
    (∀j:Fin n,0≤e j ∧ e j≤E) ∧ 0≤B ∧
    B≤67584*τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*e j) ∧
    B≤135168*τ*Scales.h L^Scales.beta q*E ∧
    (n=0→E=0 ∧ B=0 ∧ ∀h:Fin 2,F h=0) ∧
    ∀(θ0:ℝ)(p:Fin 2→FullChartSmooth.Parameters),
      (∀h,(p h).1∈smallSaddleBox)→(∀h,|(p h).2.1-θ0|≤Real.pi/8)→
      (∀h,‖(p h).2.2‖≤1/16)→
      (∀h,CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))=
        FullChartSmooth.inverseTuple (p h))→
      |SourceProjectedExteriorDifference.projected θ0 (p 0) (F 0)-
        SourceProjectedExteriorDifference.projected θ0 (p 1) (F 1)|≤
      Cproj*(32*τ*Scales.h L^Scales.beta q*‖p 0-p 1‖+B)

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
        CenteredLowerFieldData q L T κ Λ τStar Cproj ε μ n G :=by
  obtain ⟨Cproj,hCproj,hProject⟩:=SourceProjectedExteriorDifference.exists_anchored_bound
  obtain ⟨Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerNeutralTailCouplingC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,?_⟩
  dsimp only [CenteredLowerFieldData]
  intro t ht hClock
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j l=>center (μ h j l t)
  let c:=fun h j=>HierarchyAlignedPositions.center b h j
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
    (Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)
  let E:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
     67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n ε (μ h) t
  let F:=fun h z=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  let V:=fun h (j:Fin n) l=>canonicalVelocity (fun y=>(Scales.Gamma q L j*ε l)*μ h j l t y)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have htH:∀h,t∈Icc (0:ℝ) (H h):=fun h=>⟨ht.1,ht.2.trans (hTH h)⟩
  have hjN (h:Fin 2) (j:Fin n):(j:ℕ)≤N h:=j.isLt.le.trans (hnN h)
  have hGeometry:=HierarchySourceMeanBallGapC1.at_time hq hL hδ hδmax hMargin
    hflow μ μ0 htr h1 hTop hpos hmass t htH
    (fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t)
    (fun h j hj l=>hcarrier h t ht j hj l)
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun y:Plane=>μ h n i t y • y) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ h n i t) y • y) volume ∧
      center (density d 1 (μ h n i t))=d⁻¹ • b h n i:=
    SourceProbabilityMoments.centroid hd (hGeometry.1 h n (hnN h) i).2.1
      (hcarrier h t ht n (hnN h) i)
  have hFar (j:Fin n):4*Scales.a q L j≤Scales.R L j/2:=by
    have hσObs:σObs≤1:=by
      rw [←hMatched 0 0 ⟨le_rfl,hT.le⟩ j]
      exact hσhi 0 0 ⟨le_rfl,hT.le⟩ j (hjN 0 j)
    have hηj:Scales.eta q L j≤1:=by
      have hh:Scales.eta q L j<σObs/4/16:=(hη j).trans hη0.2
      linarith only [hh,hσObs]
    have ha:Scales.a q L j≤Scales.d q L j:=
      (mul_le_mul_of_nonneg_left hηj (Scales.d_pos q L j).le).trans_eq (mul_one _)
    have hdj:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq
      (Scales.L_pos_of_log_eight_le hL).le j
    have hh:=mul_le_mul_of_nonneg_right (Scales.exp_neg_L_le_one_eighth hL) (Scales.R_pos L j).le
    have hh':Scales.h L*Scales.R L j≤Scales.R L j/8:=hh.trans_eq (by ring)
    calc
      _≤4*(Scales.R L j/8):=mul_le_mul_of_nonneg_left (ha.trans (hdj.trans hh')) (by norm_num)
      _=Scales.R L j/2:=by ring
  have hPosition (j:Fin n) (l:Fin 4) (z:Plane):
      ‖(c 0 n+d • z-b 0 j l)-(c 1 n+d • z-b 1 j l)‖≤
        Scales.R L j*Cc j+Scales.d q L j*Dy j l:=by
    have hj:=HierarchyAlignedPositions.position_difference q L b n j l
    rw [add_assoc] at hj
    have he:(c 0 n+d • z-b 0 j l)-(c 1 n+d • z-b 1 j l)=
        -(Scales.R L j • HierarchyAlignedPositions.alignedCenterDifference L b n j+
          Scales.d q L j • (HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
            HierarchyAlignedPositions.normalizedPosition q L b 1 j l)):=by
      rw [add_sub_right_comm (c 0 n) (d • z) (b 0 j l),
        add_sub_right_comm (c 1 n) (d • z) (b 1 j l),add_sub_add_right_eq_sub,
        sub_sub_sub_comm,hj]
      change HierarchyAlignedPositions.centerDifference b n-
        (HierarchyAlignedPositions.centerDifference b n+_)=_
      exact sub_add_eq_sub_sub _ _ _ |>.trans (by simp)
    rw [he,norm_neg]
    exact (norm_add_le _ _).trans_eq (by
      simp only [norm_smul,Real.norm_of_nonneg (Scales.R_pos L j).le,
        Real.norm_of_nonneg (Scales.d_pos q L j).le,Cc,Dy])
  have hBallPoint (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      c h n+d • z∈Metric.closedBall (c h n) (2*d):=by
    have hz':‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    simp only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hz' hd.le).trans_eq (mul_comm _ _)
  have hRadius (j:Fin n):max (Scales.R L n) (Scales.R L j)/2=Scales.R L j/2:=by
    rw [max_eq_right (StoppedHierarchySeparation.radius_antitone
      (Scales.L_pos_of_log_eight_le hL).le j.isLt.le)]
  have hGap (j:Fin n) (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      (∀l:Fin 4,Scales.R L j/2≤‖c h n+d • z-b h j l‖) ∧
      (∀l:Fin 4,∀ᵐy∂(volume:Measure Plane),μ h j l t y≠0→
        Scales.R L j/2≤‖c h n+d • z-y‖):=by
    simpa only [hRadius j,b,CorrectedEnergyStatic.center] using hGeometry.2.2 n j (Ne.symm (Nat.ne_of_lt j.isLt))
      hnN (fun h=>hjN h j) h (c h n+d • z) (hBallPoint h z hz)
  have hJet (j:Fin n) (l:Fin 4) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (V 0 j l) (c 0 n+d • z) ∧
      DifferentiableAt ℝ (V 1 j l) (c 1 n+d • z) ∧
      ‖fderiv ℝ (V 0 j l) (c 0 n+d • z)-fderiv ℝ (V 1 j l) (c 1 n+d • z)‖≤
        Scales.Gamma q L j*((16/(Scales.R L j/2)^3)*(Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
          (4224*(Scales.a q L j)^2/(Scales.R L j/2)^4)*D j l):=by
    have hτj:=Scales.tau_pos q L j
    have hRj:=Scales.R_pos L j
    have hs:t/Scales.tau q L j∈Icc (0:ℝ) (min (T/Scales.tau q L j) τStar):=
      ⟨div_nonneg ht.1 hτj.le,le_min (div_le_div_of_nonneg_right ht.2 hτj.le) (hClock j)⟩
    have hp:=(hDonor j l).2.2.2.2 ⟨t/Scales.tau q L j,hs⟩ (Scales.R L j/2)
      (half_pos (Scales.R_pos L j)) (hFar j) (c 0 n+d • z) (c 1 n+d • z)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] using (hGap j 0 z hz).1 l)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] using (hGap j 1 z hz).1 l)
    dsimp only [HierarchyWienerPhysicalFieldComparisonC1.PhysicalComparison] at hp
    simp only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] at hp
    rcases hp with ⟨_,_,_,_,_,_,_,_,hF,hK,_,_,_,hDiff,_⟩
    refine ⟨hF,hK,?_⟩
    change ‖fderiv ℝ (V 0 j l) (c 0 n+d • z)-fderiv ℝ (V 1 j l) (c 1 n+d • z)‖≤_ at hDiff
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one] at hDiff
    exact hDiff.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hPosition j l z) (by positivity)) le_rfl)
      (Scales.Gamma_pos q L j).le)
  have hAbsolute (h:Fin 2) (j:Fin n) (l:Fin 4) (z:Plane)
      (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (V h j l) (c h n+d • z)‖≤4*Scales.Gamma q L j/(Scales.R L j)^2:=by
    have hp:=hGeometry.1 h j (hjN h j) l
    have hh:=HierarchyExteriorGradient.canonical_gradient_bound (memLp_one_iff_integrable.mp hp.1)
      hp.2.2.1 hp.2.2.2.1 (half_pos (Scales.R_pos L j)) ((hGap j h z hz).2 l)
    have he:V h j l=(Scales.Gamma q L j*ε l) • canonicalVelocity (μ h j l t):=
      CanonicalHierarchyComponent.canonical_mul _ _
    rw [he,fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one]
    exact (mul_le_mul_of_nonneg_left hh.2.2.2 (Scales.Gamma_pos q L j).le).trans_eq (by
      field_simp [(Scales.R_pos L j).ne'];ring)
  have hUEq (h:Fin 2):U h=(fun x=>∑j:Fin n,∑l:Fin 4,V h j l x):=by
    funext x
    simp only [U,HierarchyNormalizedRemoteSplit.lower,HierarchyVelocitySplitting.configuration]
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    exact (congrFun (CanonicalHierarchyComponent.canonical_mul (Scales.Gamma q L j*ε l) (μ h j l t)) x).symm
  have hUD (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (U h) (c h n+d • z):=by
    rw [hUEq h]
    apply DifferentiableAt.fun_sum
    intro j _
    apply DifferentiableAt.fun_sum
    intro l _
    fin_cases h
    · exact (hJet j l z hz).1
    · exact (hJet j l z hz).2.1
  have hUderiv (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      fderiv ℝ (U h) (c h n+d • z)=∑j:Fin n,∑l:Fin 4,fderiv ℝ (V h j l) (c h n+d • z):=by
    have hv (j:Fin n) (l:Fin 4):DifferentiableAt ℝ (V h j l) (c h n+d • z):=by
      fin_cases h
      · exact (hJet j l z hz).1
      · exact (hJet j l z hz).2.1
    rw [hUEq h,fderiv_fun_sum (fun j _=>DifferentiableAt.fun_sum (fun l _=>hv j l))]
    apply Finset.sum_congr rfl
    intro j _
    exact fderiv_fun_sum (fun l _=>hv j l)
  have hMass:(∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2)≤2*Scales.h L^Scales.beta q:=by
    have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
    have hr:0<Scales.nu q-2:=sub_pos.mpr (Scales.two_lt_nu hq)
    have hDecay:Real.log 2≤L*(Scales.nu q-2):=by
      rw [Scales.nu_sub_two hq]
      nlinarith only [hScale]
    have hs:=Scales.ExteriorHierarchySums.radius_power_sum_le hL0 hr hDecay 0 n
    have hR0:Scales.R L 0^(Scales.nu q-2)=1:=by simp [Scales.R]
    simp only [Nat.zero_add,hR0,mul_one] at hs
    calc
      _=Scales.h L^Scales.beta q*(∑j∈Finset.range n,Scales.R L j^(Scales.nu q-2)):=by
        rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>Scales.ExteriorHierarchySums.Gamma_div_radius_pow q L j 2)
      _≤Scales.h L^Scales.beta q*2:=mul_le_mul_of_nonneg_left hs
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      _=2*Scales.h L^Scales.beta q:=mul_comm _ _
  have hUAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (U h) (c h n+d • z)‖≤32*Scales.h L^Scales.beta q:=by
    rw [hUderiv h z hz]
    calc
      _≤∑j:Fin n,∑l:Fin 4,‖fderiv ℝ (V h j l) (c h n+d • z)‖:=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>norm_sum_le _ _))
      _≤∑j:Fin n,∑l:Fin 4,4*Scales.Gamma q L j/(Scales.R L j)^2:=
        Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun l _=>hAbsolute h j l z hz))
      _=16*(∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>by ring)
      _≤16*(2*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left hMass (by norm_num)
      _=32*Scales.h L^Scales.beta q:=by ring
  have hScalar (j:Fin n) (l:Fin 4):
      Scales.Gamma q L j*((16/(Scales.R L j/2)^3)*(Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
        (4224*(Scales.a q L j)^2/(Scales.R L j/2)^4)*D j l)=
      (Scales.Gamma q L j/(Scales.R L j)^2)*
        (128*Cc j+128*Scales.positionRatio q L j*Dy j l+
          67584*(Scales.a q L j/Scales.R L j)^2*D j l):=by
    dsimp only [Scales.positionRatio]
    field_simp [(Scales.R_pos L j).ne']
    ring
  have hUDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      τ*‖fderiv ℝ (U 0) (c 0 n+d • z)-fderiv ℝ (U 1) (c 1 n+d • z)‖≤B:=by
    rw [hUderiv 0 z hz,hUderiv 1 z hz,←Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ hτ.le
    change ‖_‖≤∑j:Fin n,_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_)
    rw [←Finset.sum_sub_distrib]
    calc
      _≤∑l:Fin 4,‖fderiv ℝ (V 0 j l) (c 0 n+d • z)-fderiv ℝ (V 1 j l) (c 1 n+d • z)‖:=norm_sum_le _ _
      _≤∑l:Fin 4,(Scales.Gamma q L j/(Scales.R L j)^2)*
          (128*Cc j+128*Scales.positionRatio q L j*Dy j l+67584*(Scales.a q L j/Scales.R L j)^2*D j l):=by
        apply Finset.sum_le_sum
        intro l _
        exact (hJet j l z hz).2.2.trans_eq (hScalar j l)
      _=(Scales.Gamma q L j/(Scales.R L j)^2)*
          (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
           67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)):=by
        rw [←Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum]
        ring
  have hFJet (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt (F h) (τ • fderiv ℝ (U h) (c h n+d • z)) z:=by
    have hAffine:HasFDerivAt (fun z:Plane=>c h n+d • z)
        (d • ContinuousLinearMap.id ℝ Plane) z:=
      ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
    have hh:=(((hUD h z hz).hasFDerivAt.comp z hAffine).sub_const (U h (c h n))).const_smul (τ/d)
    convert! hh using 1
    ext v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']
  have hF0 (h:Fin 2):F h 0=0:=by simp only [F,smul_zero,add_zero,sub_self]
  have hFAbs (h:Fin 2) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F h) z ∧ ‖fderiv ℝ (F h) z‖≤32*τ*Scales.h L^Scales.beta q:=by
    refine ⟨(hFJet h z hz).differentiableAt,?_⟩
    rw [(hFJet h z hz).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left (hUAbs h z hz) hτ.le).trans_eq (by ring)
  have hFDiff (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      DifferentiableAt ℝ (F 0-F 1) z ∧ ‖fderiv ℝ (F 0-F 1) z‖≤B:=by
    have hh:=(hFJet 0 z hz).sub (hFJet 1 z hz)
    refine ⟨hh.differentiableAt,?_⟩
    rw [hh.fderiv,←smul_sub,norm_smul,Real.norm_of_nonneg hτ.le]
    exact hUDiff z hz
  have hD (j:Fin n) (l:Fin 4):0≤D j l:=
    tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
  have hY (j:Fin n):0≤Scales.positionRatio q L j*(∑l:Fin 4,Dy j l):=
    mul_nonneg (Scales.positionRatio_pos q L j).le (Finset.sum_nonneg fun l _=>norm_nonneg _)
  have hG (j:Fin n):0≤(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l):=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _=>hD j l)
  have he (j:Fin n):0≤e j:=add_nonneg (add_nonneg (norm_nonneg _) (hY j)) (hG j)
  have hEMax (j:Fin n):e j≤E:=by
    have hh:Real.toNNReal (e j)≤(Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):=
      Finset.le_sup (f:=fun j:Fin n=>Real.toNNReal (e j)) (Finset.mem_univ j)
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hh)
  have hB0:0≤B:=by
    apply mul_nonneg hτ.le
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
    have hCc:0≤Cc j:=norm_nonneg _
    have hYD:=hY j
    have hGD:=hG j
    have hh:0≤512*Cc j+128*(Scales.positionRatio q L j*(∑l:Fin 4,Dy j l))+
        67584*((Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)):=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCc) (mul_nonneg (by norm_num) hYD))
        (mul_nonneg (by norm_num) hGD)
    simpa only [mul_assoc] using hh
  have hBE:B≤67584*τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*e j):=by
    calc
      _≤τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*(67584*e j)):=by
        apply mul_le_mul_of_nonneg_left _ hτ.le
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
        have hCc:0≤Cc j:=norm_nonneg _
        have hYD:=hY j
        have hGD:=hG j
        dsimp only [e]
        nlinarith only [hCc,hYD,hGD]
      _=67584*τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*e j):=by
        rw [Finset.mul_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>by ring)
  have hBMax:B≤135168*τ*Scales.h L^Scales.beta q*E:=by
    have hE0:0≤E:=NNReal.coe_nonneg _
    calc
      _≤67584*τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*e j):=hBE
      _≤67584*τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*E):=by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hτ.le)
        exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hEMax j)
          (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
      _=67584*τ*((∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2)*E):=by rw [Finset.sum_mul]
      _≤67584*τ*((2*Scales.h L^Scales.beta q)*E):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hMass hE0) (mul_nonneg (by norm_num) hτ.le)
      _=135168*τ*Scales.h L^Scales.beta q*E:=by ring
  refine ⟨hMom,hF0,hFAbs,hFDiff,fun j=>⟨he j,hEMax j⟩,hB0,hBE,hBMax,?_,?_⟩
  · intro hn0
    subst n
    simp [HierarchyNormalizedRemoteSplit.lower]
    rfl
  · intro θ0 p hp hθ hξ _hActual
    exact hProject θ0 (p 0) (p 1) (F 0) (F 1) (32*τ*Scales.h L^Scales.beta q) B
      (hp 0) (hp 1) (hθ 0) (hθ 1) (hξ 0) (hξ 1) (hF0 0) (hF0 1)
      (fun z hz=>(hFAbs 0 z hz).1) (fun z hz=>(hFAbs 0 z hz).2)
      (fun z hz=>(hFDiff z hz).1) (fun z hz=>(hFDiff z hz).2)

end EulerLean.Patch.HierarchyMatchedLowerCenteredFieldC1
