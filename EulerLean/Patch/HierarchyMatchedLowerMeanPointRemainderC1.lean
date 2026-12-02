import EulerLean.Patch.HierarchyMatchedLowerMeanShapeSumC1

/-!
# Actual unsigned mean point remainder for the SAME original graph family

Source printed49--50, before (5.16). ONE181 chooses the SAME graphs and
retains every old output. The actual full-nonself integral remainder is
averaged UNSIGNED after genuine component integrability. Exact finite
mean algebra precedes the proportional bound, retaining THREE signed
companions, eta4 full gradient discrepancy and native donor clock/age.
Actual interior component jets give the true mean jet; no law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanPointRemainderC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open Vortex
open scoped ENNReal Topology

/-- OUTPUT only: literal unsigned mean remainder and its actual interior jet. -/
def MeanPointRemainderData (q L T κ Λ R M C σObs τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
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
  let Rmean:=fun h t=>SourceRigidResidual.mean (fun i=>r h i t)
  let c:=fun h s=>SourceRigidResidual.mean (fun i=>centroid (μ h j i) s)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→
    Rmean 0 t-Rmean 1 t=(∑i:Fin 4,(r 0 i t-r 1 i t))/4 ∧
    ‖Rmean 0 t-Rmean 1 t‖≤((∑i:Fin 4,B i t)+
      ∑i:Fin 4,∑l∈Finset.univ.erase i,|Γ l| *
        ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t))/4 ∧
    (t∈Ioo (0:ℝ) T→∀h,HasDerivAt (c h)
      (SourceRigidResidual.mean (fun i=>remote h t (b h i t))+
        SourceRigidResidual.mean (fun i=>point h i t)+Rmean h t) t)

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
        MeanShapeSumData q L T κ Λ τStar ε μ n G ∧
        ∀j:Fin n,MeanPointRemainderData q L T κ Λ R M C σObs τStar N ε μ j (G j)   :=by
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerMeanShapeSumC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Yflow hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,hBall,hShape,hShapeSum⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,hBall,hShape,hShapeSum,?_⟩
  intro j
  dsimp only [MeanPointRemainderData]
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
  let A:=fun i=>TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  let Q:=fun i l t=>|Γ l| *((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t)
  intro t ht hClock
  have hData (i:Fin 4):=(hRemainder j) t ht hClock i
  have hMeanSum (v:Fin 4→Plane):SourceRigidResidual.mean v=(∑i:Fin 4,v i)/4:=by
    rw [Fin.sum_univ_four]
    rfl
  have hIdentity:Rmean 0 t-Rmean 1 t=(∑i:Fin 4,(r 0 i t-r 1 i t))/4:=by
    dsimp only [Rmean]
    rw [hMeanSum,hMeanSum,←sub_div]
    exact congrArg (fun z:Plane=>z/4)
      (Finset.sum_sub_distrib (s:=Finset.univ) (f:=fun i:Fin 4=>r 0 i t) (g:=fun i:Fin 4=>r 1 i t)).symm
  have hEach (i:Fin 4):‖r 0 i t-r 1 i t‖≤B i t+∑l∈Finset.univ.erase i,Q i l t:=
    (hData i).2.2.1
  have hBound:‖Rmean 0 t-Rmean 1 t‖≤((∑i:Fin 4,B i t)+
      ∑i:Fin 4,∑l∈Finset.univ.erase i,Q i l t)/4:=by
    rw [hIdentity,norm_div]
    norm_num only [Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ)≤4)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _=>hEach i)).trans_eq
      (Finset.sum_add_distrib))
  change Rmean 0 t-Rmean 1 t=(∑i:Fin 4,(r 0 i t-r 1 i t))/4 ∧
    ‖Rmean 0 t-Rmean 1 t‖≤((∑i:Fin 4,B i t)+∑i:Fin 4,∑l∈Finset.univ.erase i,Q i l t)/4 ∧ _
  refine ⟨hIdentity,hBound,?_⟩
  intro htO h
  have hJet (i:Fin 4):HasDerivAt (centroid (μ h j i))
      (remote h t (b h i t)+point h i t+r h i t) t:=
    ((hData i).2.2.2 htO h).1
  have hMeanJet:HasDerivAt (c h) (SourceRigidResidual.mean
      (fun i=>remote h t (b h i t)+point h i t+r h i t)) t:=by
    have he (v:Plane):v/4=(1/4:ℝ) • v:=by
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
    dsimp only [c,SourceRigidResidual.mean,Vortex.centroid]
    simp_rw [he]
    exact HasDerivAt.const_smul (1/4:ℝ) ((((hJet 0).add (hJet 1)).add (hJet 2)).add (hJet 3))
  have hMeanRate:SourceRigidResidual.mean (fun i=>remote h t (b h i t)+point h i t+r h i t)=
      SourceRigidResidual.mean (fun i=>remote h t (b h i t))+
        SourceRigidResidual.mean (fun i=>point h i t)+Rmean h t:=by
    dsimp only [Rmean]
    rw [hMeanSum,hMeanSum,hMeanSum,hMeanSum,Finset.sum_add_distrib,Finset.sum_add_distrib,
      add_div,add_div]
  rw [hMeanRate] at hMeanJet
  exact hMeanJet

end EulerLean.Patch.HierarchyMatchedLowerMeanPointRemainderC1
