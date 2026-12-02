import EulerLean.Patch.HierarchyMatchedLowerObserverIncrementC1
import EulerLean.Patch.HierarchySourceMeanSegmentGapC1
import EulerLean.Patch.HierarchyAlignedPositions

/-!
# Actual common larger-donor relative-mean increments

Source printed50--51, the j<k<n part of (5.16). ONE retained graph family,
actual all-tag transport and macro localization precede the entire receiver
segment gap. The double-observer estimate keeps receiver length before
normalization by R_k. Both literal component and whole four-tag source
increments are bounded with actual aligned mean and source-shape differences.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanIncrementC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyAlignedPositions
open scoped ENNReal Topology

/-- OUTPUT only: original larger-source increments at actual unsigned means. -/
def MeanIncrementData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let b:=fun h j l t=>CorrectedEnergyStatic.center (μ h j l t)
  let c:=fun h j t=>HierarchyAlignedPositions.center (fun h j l=>b h j l t) h j
  let Cc:=fun j t=>‖alignedCenterDifference L (fun h j l=>b h j l t) n j‖
  let Dy:=fun j l t=>‖normalizedPosition q L (fun h j l=>b h j l t) 0 j l-
    normalizedPosition q L (fun h j l=>b h j l t) 1 j l‖
  let F:=fun h j l t=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let S:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ h j l t) j
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  ∀j k:Fin n,(j:ℕ)<k→∀t∈Icc (0:ℝ) T,t/Scales.tau q L j≤τStar→
    (∀l:Fin 4,
      ‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
        (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖/Scales.R L k≤
      (Scales.Gamma q L j/(Scales.R L j)^2)*
        (48*Cc k t+256*Cc j t+256*Scales.positionRatio q L j*Dy j l t+
          135168*(Scales.a q L j/Scales.R L j)^2*D j l t)) ∧
    ‖(S 0 j t (c 0 k t)-S 0 j t (c 0 n t))-
      (S 1 j t (c 1 k t)-S 1 j t (c 1 n t))‖/Scales.R L k≤
      (Scales.Gamma q L j/(Scales.R L j)^2)*
        (192*Cc k t+1024*Cc j t+256*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l t)+
          135168*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l t))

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
        MeanIncrementData q L T κ Λ τStar ε μ n G :=by
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerObserverIncrementC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,?_⟩
  dsimp only [MeanIncrementData]
  let b:=fun h j l t=>CorrectedEnergyStatic.center (μ h j l t)
  let cfg:=fun t h j l=>b h j l t
  let c:=fun h j t=>HierarchyAlignedPositions.center (cfg t) h j
  let Cc:=fun j t=>‖alignedCenterDifference L (cfg t) n j‖
  let Dy:=fun j l t=>‖normalizedPosition q L (cfg t) 0 j l-normalizedPosition q L (cfg t) 1 j l‖
  let F:=fun h j l t=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let S:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ h j l t) j
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  intro j k hjk t ht hClock
  have hRj:=Scales.R_pos L j
  have hRk:=Scales.R_pos L k
  have hdj:=Scales.d_pos q L j
  have hΓj:=Scales.Gamma_pos q L j
  have hσObs:σObs≤1:=by
    rw [←hMatched 0 0 ⟨le_rfl,hT.le⟩ j]
    exact hσhi 0 0 ⟨le_rfl,hT.le⟩ j (j.isLt.le.trans (hnN 0))
  have hηj:Scales.eta q L j≤1:=by
    have hh:Scales.eta q L j<σObs/4/16:=(hη j).trans hη0.2
    linarith only [hh,hσObs]
  have hGeom:=HierarchySourceMeanSegmentGapC1.at_time hq hL hδ hδmax hjk k.isLt hηj hnN
    hflow μ μ0 htr h1 hTop hpos hmass t (fun h=>⟨ht.1,ht.2.trans (hTH h)⟩)
    (fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t)
    (fun h m hm l=>hcarrier h t ht m hm l)
  have hLength (h:Fin 2):‖c h k t-c h n t‖≤2*Scales.R L k:=hGeom.2.2.1 h
  have hFar:4*Scales.a q L j≤Scales.R L j/2:=hGeom.2.2.2.2
  have hGap (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (h:Fin 2) (l:Fin 4):
      Scales.R L j/2≤‖c h n t+s • (c h k t-c h n t)-b h j l t‖:=hGeom.2.2.2.1 h s hs l
  have hDv:‖(c 0 k t-c 0 n t)-(c 1 k t-c 1 n t)‖=Scales.R L k*Cc k t:=by
    dsimp only [Cc,alignedCenterDifference,centerDifference]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Scales.R_pos L k).le),
      ←mul_assoc,mul_inv_cancel₀ (Scales.R_pos L k).ne',one_mul]
    exact congrArg norm (sub_sub_sub_comm _ _ _ _)
  have hP (l:Fin 4):‖(c 0 n t-b 0 j l t)-(c 1 n t-b 1 j l t)‖≤
      Scales.R L j*Cc j t+Scales.d q L j*Dy j l t:=by
    have he:(c 0 n t-b 0 j l t)-(c 1 n t-b 1 j l t)=
      -(Scales.R L j • alignedCenterDifference L (cfg t) n j+
        Scales.d q L j • (normalizedPosition q L (cfg t) 0 j l-normalizedPosition q L (cfg t) 1 j l)):=by
      have hh:=HierarchyAlignedPositions.position_difference q L (cfg t) n j l
      rw [add_assoc] at hh
      change b 0 j l t-b 1 j l t=(c 0 n t-c 1 n t)+_ at hh
      rw [sub_sub_sub_comm,hh]
      rw [sub_add_eq_sub_sub,sub_self,zero_sub]
    rw [he,norm_neg]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (Scales.R_pos L j).le,
        Real.norm_of_nonneg (Scales.d_pos q L j).le])
  have hLabel (l:Fin 4):
      ‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
        (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖/Scales.R L k≤
      (Scales.Gamma q L j/(Scales.R L j)^2)*
        (48*Cc k t+256*Cc j t+256*Scales.positionRatio q L j*Dy j l t+
          135168*(Scales.a q L j/Scales.R L j)^2*D j l t):=by
    have hh:=(hIncrement j) t ht hClock l (Scales.R L j/2) (half_pos (Scales.R_pos L j)) hFar
      (fun h=>c h k t) (fun h=>c h n t) (fun s hs h=>hGap s hs h l)
    change ‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
        (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖≤
      |Scales.Gamma q L j*ε l| *((4/(Scales.R L j/2)^2)*
        ‖(c 0 k t-c 0 n t)-(c 1 k t-c 1 n t)‖+
        ((16/(Scales.R L j/2)^3)*(‖(c 0 n t-b 0 j l t)-(c 1 n t-b 1 j l t)‖+
          ‖(c 0 k t-c 0 n t)-(c 1 k t-c 1 n t)‖)+
          (4224*(Scales.a q L j)^2/(Scales.R L j/2)^4)*D j l t)*‖c 0 k t-c 0 n t‖) at hh
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one,hDv] at hh
    have hD:0≤D j l t:=RegularLogRemainderDifference.wienerNorm_nonneg _ _ _
    have hPosition:=hP l
    have hB:0≤(16/(Scales.R L j/2)^3)*
        (Scales.R L j*Cc j t+Scales.d q L j*Dy j l t+Scales.R L k*Cc k t)+
        (4224*(Scales.a q L j)^2/(Scales.R L j/2)^4)*D j l t:=by
      dsimp only [Cc,Dy]
      positivity
    have hPre:=hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hPosition le_rfl) (by positivity)) le_rfl)
        (hLength 0) (norm_nonneg _) hB)) (Scales.Gamma_pos q L j).le)
    have hNum:Scales.Gamma q L j*((4/(Scales.R L j/2)^2)*(Scales.R L k*Cc k t)+
        ((16/(Scales.R L j/2)^3)*(Scales.R L j*Cc j t+Scales.d q L j*Dy j l t+Scales.R L k*Cc k t)+
        (4224*(Scales.a q L j)^2/(Scales.R L j/2)^4)*D j l t)*(2*Scales.R L k))/Scales.R L k=
      (Scales.Gamma q L j/(Scales.R L j)^2)*
        ((16+256*(Scales.R L k/Scales.R L j))*Cc k t+256*Cc j t+
          256*Scales.positionRatio q L j*Dy j l t+135168*(Scales.a q L j/Scales.R L j)^2*D j l t):=by
      dsimp only [Scales.positionRatio]
      field_simp [(Scales.R_pos L j).ne',(Scales.R_pos L k).ne']
      ring
    apply (div_le_div_of_nonneg_right hPre (Scales.R_pos L k).le).trans
    rw [hNum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add (add_le_add (add_le_add _ le_rfl) le_rfl) le_rfl
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hr:Scales.R L k/Scales.R L j≤1/8:=
      (div_le_iff₀ (Scales.R_pos L j)).mpr (by
        simpa only [div_eq_mul_inv,mul_comm,one_mul] using StoppedHierarchySeparation.finer_radius_le_eighth hL hjk)
    linarith only [hr]
  refine ⟨hLabel,?_⟩
  have hSumEq (h:Fin 2) (x:Plane):S h j t x=∑l:Fin 4,F h j l t x:=by
    dsimp only [S,HierarchyVelocitySplitting.configuration]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [F]
    rw [CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply]
  have hSum:‖(S 0 j t (c 0 k t)-S 0 j t (c 0 n t))-
      (S 1 j t (c 1 k t)-S 1 j t (c 1 n t))‖≤
      ∑l:Fin 4,‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
        (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖:=by
    simp only [hSumEq,←Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  calc
    _≤(∑l:Fin 4,‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
        (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖)/Scales.R L k:=
      div_le_div_of_nonneg_right hSum (Scales.R_pos L k).le
    _=∑l:Fin 4,‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
        (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖/Scales.R L k:=Finset.sum_div _ _ _
    _≤∑l:Fin 4,(Scales.Gamma q L j/(Scales.R L j)^2)*
        (48*Cc k t+256*Cc j t+256*Scales.positionRatio q L j*Dy j l t+
          135168*(Scales.a q L j/Scales.R L j)^2*D j l t):=
      Finset.sum_le_sum fun l _=>hLabel l
    _= _:=by
      simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring

end EulerLean.Patch.HierarchyMatchedLowerMeanIncrementC1
