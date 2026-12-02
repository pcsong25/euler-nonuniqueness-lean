import EulerLean.Patch.HierarchyMatchedLowerMeanPointGroupC1

/-!
# Actual native coefficients of the matched lower mean remainder

Source printed50--51. ONE parent retains ALL outputs and the SAME graph
family. Exact THREE-companion counts and actual centered pair algebra
preserve native graph ages, eta squared and the FULL eta-four nonself
gradient term. No error envelope, variance cap or new graph is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanRemainderWeightsC1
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

private theorem three_count (f:Fin 4→ℝ):
    (∑i:Fin 4,∑l∈Finset.univ.erase i,f l)=3*∑l:Fin 4,f l:=by
  have he (i:Fin 4):(∑l∈Finset.univ.erase i,f l)=(∑l:Fin 4,f l)-f i:=
    Finset.sum_erase_eq_sub (Finset.mem_univ i)
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- OUTPUT only: literal full mean remainder on its original native weights. -/
def MeanRemainderWeightsData (q L T κ Λ R M C σObs τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n k:ℕ)
    (G:Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let η:=Scales.eta q L k
  let b:=fun h i t=>center (μ h k i t)
  let Γ:=fun l=>Scales.Gamma q L k*ε l
  let W:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l t)
  let F:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) k ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h k i t x • W h i t x)-(F h t (b h i t)+point h i t)
  let Rmean:=fun h t=>SourceRigidResidual.mean (fun i=>r h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (W 0 i) (W 1 i) (b 0 i) (b 1 i)
  let D:=fun i t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G i 0 ((t/τ)/η^2)-G i 1 ((t/τ)/η^2)))
  let Dy:=fun i t=>‖HierarchyAlignedPositions.normalizedPosition q L
    (fun h j l=>center (μ h j l t)) 0 k i-HierarchyAlignedPositions.normalizedPosition q L
    (fun h j l=>center (μ h j l t)) 1 k i‖
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→
    (Scales.tau q L n/Scales.R L k)*‖Rmean 0 t-Rmean 1 t‖≤
      (C*M/4+25344/σObs^3)*(Scales.tau q L n/τ)*(d/Scales.R L k)*η^2*(∑i:Fin 4,D i t)+
      (9216/σObs^4)*(Scales.tau q L n/τ)*(d/Scales.R L k)*η^2*(∑i:Fin 4,Dy i t)+
      (C/4)*(Scales.tau q L n*d/Scales.R L k)*η^4*(∑i:Fin 4,A i t)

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
        (∀k:Fin n,ReducedMeanDifferenceData q L T κ Λ R M C σObs τStar Cp N ε μ n k (G k)) ∧
        MeanPointGroupData q L T κ Λ τStar ε μ n G ∧
        ∀k:Fin n,MeanRemainderWeightsData q L T κ Λ R M C σObs τStar N ε μ n k (G k)  :=by
  obtain ⟨Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerMeanPointGroupC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,?_⟩
  intro k
  dsimp only [MeanRemainderWeightsData]
  intro t ht hClock
  let R:=σObs/4
  let M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let η:=Scales.eta q L k
  let a:=Scales.a q L k
  let ell:=σObs*d/2
  let b:=fun h i s=>center (μ h k i s)
  let cfg:=fun h j l=>center (μ h j l t)
  let y:=fun h i=>HierarchyAlignedPositions.normalizedPosition q L cfg h k i
  let v:=fun i=>y 0 i-y 1 i
  let W:=fun h i s=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l s)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (W 0 i) (W 1 i) (b 0 i) (b 1 i) t
  let D:=fun i=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G k i 0 ((t/τ)/η^2)-G k i 1 ((t/τ)/η^2)))
  have hScale (h:Fin 2) (i:Fin 4):d • y h i=b h i t-HierarchyAlignedPositions.center cfg h k:=by
    dsimp only [y,HierarchyAlignedPositions.normalizedPosition,d]
    rw [smul_smul,mul_inv_cancel₀ (Scales.d_pos q L k).ne',one_smul]
  have hPair (i l:Fin 4):‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖=d*‖v i-v l‖:=by
    have he:d • (v i-v l)=(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t):=by
      dsimp only [v]
      rw [sub_sub_sub_comm,smul_sub,smul_sub,smul_sub,hScale,hScale,hScale,hScale,
        sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    rw [←he,norm_smul,Real.norm_of_nonneg (Scales.d_pos q L k).le]
  have hAbs (l:Fin 4):|Scales.Gamma q L k*ε l|=Scales.Gamma q L k:=by
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L k),hε l,mul_one]
  have hData:=(hMeanRemainder k) t ht hClock
  have hB:=mul_le_mul_of_nonneg_left hData.2.1
    (div_pos (Scales.tau_pos q L n) (Scales.R_pos L k)).le
  change (Scales.tau q L n/Scales.R L k)*_≤
    (Scales.tau q L n/Scales.R L k)*
      (((∑i:Fin 4,C*η^2*((d/τ)*M*D i+d*η^2*A i))+
        ∑i:Fin 4,∑l∈Finset.univ.erase i,|Scales.Gamma q L k*ε l| *
          ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖))/4) at hB
  simp_rw [hAbs,hPair] at hB
  apply hB.trans
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let η:=Scales.eta q L k
  let a:=Scales.a q L k
  let Γ:=Scales.Gamma q L k
  let ell:=σObs*d/2
  have hd:0<d:=Scales.d_pos q L k
  have hell:0<ell:=half_pos (mul_pos hObs hd)
  have hPair:(∑i:Fin 4,∑l∈Finset.univ.erase i,‖v i-v l‖)≤6*∑i:Fin 4,‖v i‖:=by
    calc
      _≤∑i:Fin 4,∑l∈Finset.univ.erase i,(‖v i‖+‖v l‖):=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun l _=>norm_sub_le _ _))
      _=(∑i:Fin 4,∑l∈Finset.univ.erase i,‖v i‖)+(∑i:Fin 4,∑l∈Finset.univ.erase i,‖v l‖):=by
        simp only [Finset.sum_add_distrib]
      _=6*∑i:Fin 4,‖v i‖:=by
        rw [three_count]
        have hi (i:Fin 4):(∑l∈Finset.univ.erase i,‖v i‖)=3*‖v i‖:=by simp
        simp_rw [hi]
        rw [←Finset.mul_sum]
        ring
  have hExpr:
      (((∑i:Fin 4,C*η^2*((d/τ)*M*D i+d*η^2*A i))+
        ∑i:Fin 4,∑l∈Finset.univ.erase i,Γ*
          ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*(d*‖v i-v l‖)))/4)=
      (C*η^2*((d/τ)*M*(∑i:Fin 4,D i)+d*η^2*(∑i:Fin 4,A i))+
        Γ*((4224*a^2/ell^3)*(3*∑i:Fin 4,D i)+
          (384*a^2/ell^4)*d*(∑i:Fin 4,∑l∈Finset.univ.erase i,‖v i-v l‖)))/4:=by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.mul_sum,mul_assoc]
    rw [three_count]
  rw [hExpr]
  have hPos:0≤(Scales.tau q L n/Scales.R L k)*(Γ*(384*a^2/ell^4)*d/4):=by
    have hΓ:0<Γ:=Scales.Gamma_pos q L k
    have hτn:=Scales.tau_pos q L n
    have hR:=Scales.R_pos L k
    positivity
  have hStep:=mul_le_mul_of_nonneg_left hPair hPos
  have hBase:(Scales.tau q L n/Scales.R L k)*
      ((C*η^2*((d/τ)*M*(∑i:Fin 4,D i)+d*η^2*(∑i:Fin 4,A i))+
        Γ*((4224*a^2/ell^3)*(3*∑i:Fin 4,D i)+
          (384*a^2/ell^4)*d*(∑i:Fin 4,∑l∈Finset.univ.erase i,‖v i-v l‖)))/4)≤
      (Scales.tau q L n/Scales.R L k)*
      ((C*η^2*((d/τ)*M*(∑i:Fin 4,D i)+d*η^2*(∑i:Fin 4,A i))+
        Γ*((4224*a^2/ell^3)*(3*∑i:Fin 4,D i)+
          (384*a^2/ell^4)*d*(6*∑i:Fin 4,‖v i‖)))/4):=by
    nlinarith only [hStep]
  apply hBase.trans_eq
  change _=(C*M/4+25344/σObs^3)*(Scales.tau q L n/τ)*(d/Scales.R L k)*η^2*(∑i:Fin 4,D i)+
    (9216/σObs^4)*(Scales.tau q L n/τ)*(d/Scales.R L k)*η^2*(∑i:Fin 4,‖v i‖)+
    (C/4)*(Scales.tau q L n*d/Scales.R L k)*η^4*(∑i:Fin 4,A i)
  dsimp only [d,τ,η,a,Γ,ell,Scales.tau,Scales.a]
  field_simp [(Scales.d_pos q L k).ne',(Scales.Gamma_pos q L k).ne',hObs.ne',hc.ne',
    (Scales.R_pos L k).ne']
  ring

end EulerLean.Patch.HierarchyMatchedLowerMeanRemainderWeightsC1
