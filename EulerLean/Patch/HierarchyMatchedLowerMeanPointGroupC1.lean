import EulerLean.Patch.HierarchyMatchedLowerReducedMeanDifferenceC1

/-!
# Actual matched lower mean-point group on the original clock

Source printed50--51,(5.16). ONE parent retains the SAME graph family and
ALL original outputs. Larger-donor double increments keep their receiving
length before division; intermediate donors retain both endpoint gaps.
The special source k occurs ONCE, only at the fine mean. A finite weighted
bound precedes the finite maximum of ACTUAL aligned/source/graph errors.
No error envelope, observing chart, patch-average restoration, tail merger,
new phase, original clock or large-L choice is supplied or inferred.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanPointGroupC1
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

open HierarchyMatchedLowerReducedMeanDifferenceC1

/-- OUTPUT only: the literal lower mean-point group and actual finite-error maximum. -/
def MeanPointGroupData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let b:=fun h j l t=>center (μ h j l t)
  let c:=fun h j t=>HierarchyAlignedPositions.center (fun h j l=>b h j l t) h j
  let Cc:=fun j t=>‖HierarchyAlignedPositions.alignedCenterDifference L
    (fun h j l=>b h j l t) n j‖
  let Dy:=fun j l t=>‖HierarchyAlignedPositions.normalizedPosition q L
    (fun h j l=>b h j l t) 0 j l-HierarchyAlignedPositions.normalizedPosition q L
    (fun h j l=>b h j l t) 1 j l‖
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let e:=fun (j:Fin n) t=>Cc j t+Scales.positionRatio q L j*(∑l:Fin 4,Dy j l t)+
    (Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l t)
  let S:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ h j l t) j
  let P:=fun h (k:Fin n) t=>(∑j∈Finset.univ.erase k,
    (S h j t (c h k t)-S h j t (c h n t)))-S h k t (c h n t)
  ∀k:Fin n,∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let E:=Finset.univ.sup' ⟨k,Finset.mem_univ k⟩ (fun j:Fin n=>e j t)
    (∀j:Fin n,0≤e j t ∧ e j t≤E) ∧
    (Scales.tau q L n/Scales.R L k)*‖P 0 k t-P 1 k t‖≤
      Scales.tau q L n*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
        (192*Cc k t+135168*e j t)) ∧
    (Scales.tau q L n/Scales.R L k)*‖P 0 k t-P 1 k t‖≤
      270720*Scales.tau q L n*Scales.h L^Scales.beta q*E

private theorem mass_sum {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (n:ℕ):
    (∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2)≤2*Scales.h L^Scales.beta q:=by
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
      apply Finset.sum_congr rfl
      intro j _
      exact Scales.ExteriorHierarchySums.Gamma_div_radius_pow q L j 2
    _≤Scales.h L^Scales.beta q*2:=mul_le_mul_of_nonneg_left hs
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    _=2*Scales.h L^Scales.beta q:=mul_comm _ _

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
        MeanPointGroupData q L T κ Λ τStar ε μ n G :=by
  obtain ⟨Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerReducedMeanDifferenceC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,?_⟩
  dsimp only [MeanPointGroupData]
  intro k t ht hClock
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
  let S:=fun h j=>HierarchyVelocitySplitting.configuration q L ε (fun j l=>μ h j l t) j
  let P:=fun h=>(∑j∈Finset.univ.erase k,(S h j (c h k)-S h j (c h n)))-S h k (c h n)
  let E:=Finset.univ.sup' ⟨k,Finset.mem_univ k⟩ e
  have hD (j:Fin n) (l:Fin 4):0≤D j l:=
    tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ m).le (norm_nonneg _))
  have hY (j:Fin n):0≤Scales.positionRatio q L j*(∑l:Fin 4,Dy j l):=
    mul_nonneg (Scales.positionRatio_pos q L j).le (Finset.sum_nonneg fun l _=>norm_nonneg _)
  have hG (j:Fin n):0≤(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l):=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _=>hD j l)
  have he0 (j:Fin n):0≤e j:=add_nonneg (add_nonneg (norm_nonneg _) (hY j)) (hG j)
  have heE (j:Fin n):e j≤E:=Finset.le_sup' e (Finset.mem_univ j)
  have hCc0 (j:ℕ):0≤Cc j:=norm_nonneg _
  have hCce:Cc k≤e k:=by dsimp only [e];linarith only [hY k,hG k]
  have hCc:Cc k≤E:=hCce.trans (heE k)
  have hE0:0≤E:=(he0 k).trans (heE k)
  let f:=fun h (j:Fin n)=>if j=k then -S h k (c h n) else S h j (c h k)-S h j (c h n)
  have hP (h:Fin 2):P h=∑j:Fin n,f h j:=by
    have hErase:(∑j∈Finset.univ.erase k,f h j)=
        ∑j∈Finset.univ.erase k,(S h j (c h k)-S h j (c h n)):=by
      apply Finset.sum_congr rfl
      intro j hj
      exact if_neg (Finset.ne_of_mem_erase hj)
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ k),hErase]
    simp only [f,if_pos rfl,sub_eq_add_neg,P]
  have hTerm (j:Fin n):‖f 0 j-f 1 j‖/Scales.R L k≤
      (Scales.Gamma q L j/(Scales.R L j)^2)*(192*Cc k+135168*e j):=by
    have hCoef:0≤Scales.Gamma q L j/(Scales.R L j)^2:=
      div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _)
    by_cases hj:j=k
    · subst j
      have hh:=(hMeanPoint.2 k t ht (hClock k)).2
      simp only [f,if_pos rfl]
      rw [neg_sub_neg,norm_sub_rev]
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ hCoef
      change 64*Cc k+16*Scales.positionRatio q L k*(∑l:Fin 4,Dy k l)+
          33792*(Scales.a q L k/Scales.R L k)^2*(∑l:Fin 4,D k l)≤_
      dsimp only [e]
      nlinarith only [hCc0 k,hY k,hG k]
    · dsimp only [f]
      simp only [if_neg hj]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hjk|hkj
      · have hh:=(hMeanOld j k hjk t ht (hClock j)).2
        apply hh.trans
        apply mul_le_mul_of_nonneg_left _ hCoef
        change 192*Cc k+1024*Cc j+256*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
          135168*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)≤_
        dsimp only [e]
        nlinarith only [hCc0 j,hY j,hG j]
      · have hh:=(hMeanPoint.1 j k hkj t ht (hClock j)).2
        have hRadius:Scales.R L j≤Scales.R L k:=
          StoppedHierarchySeparation.radius_antitone
            (Scales.L_pos_of_log_eight_le hL).le hkj.le
        have hC:Scales.Gamma q L j/(Scales.R L k*Scales.R L j)≤
            Scales.Gamma q L j/(Scales.R L j)^2:=by
          apply div_le_div_of_nonneg_left (Scales.Gamma_pos q L j).le
            (pow_pos (Scales.R_pos L j) 2)
          simpa only [pow_two] using mul_le_mul_of_nonneg_right hRadius (Scales.R_pos L j).le
        apply hh.trans
        calc
          _≤(Scales.Gamma q L j/(Scales.R L j)^2)*
              (64*Cc k+128*Cc j+32*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
                67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)):=by
            apply mul_le_mul_of_nonneg_right hC
            change 0≤64*Cc k+128*Cc j+32*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
              67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)
            nlinarith only [hCc0 k,hCc0 j,hY j,hG j]
          _≤_:=by
            apply mul_le_mul_of_nonneg_left _ hCoef
            dsimp only [e]
            nlinarith only [hCc0 k,hCc0 j,hY j,hG j]
  have hWeighted:(Scales.tau q L n/Scales.R L k)*‖P 0-P 1‖≤
      Scales.tau q L n*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
        (192*Cc k+135168*e j)):=by
    have hNorm:‖P 0-P 1‖≤∑j:Fin n,‖f 0 j-f 1 j‖:=by
      rw [hP 0,hP 1,←Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    have hh:‖P 0-P 1‖/Scales.R L k≤
        ∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*(192*Cc k+135168*e j):=by
      calc
        _≤(∑j:Fin n,‖f 0 j-f 1 j‖)/Scales.R L k:=
          div_le_div_of_nonneg_right hNorm (Scales.R_pos L k).le
        _=∑j:Fin n,‖f 0 j-f 1 j‖/Scales.R L k:=Finset.sum_div _ _ _
        _≤_:=Finset.sum_le_sum fun j _=>hTerm j
    have hz:=mul_le_mul_of_nonneg_left hh (Scales.tau_pos q L n).le
    convert! hz using 1; ring
  refine ⟨fun j=>⟨he0 j,heE j⟩,hWeighted,?_⟩
  have hMass:=mass_sum hq hL hScale n
  have hBound:0≤192*Cc k+135168*E:=by positivity
  have hWeightedE:Scales.tau q L n*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
      (192*Cc k+135168*e j))≤
      Scales.tau q L n*(2*Scales.h L^Scales.beta q)*(192*Cc k+135168*E):=by
    calc
      _≤Scales.tau q L n*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
          (192*Cc k+135168*E)):=by
        apply mul_le_mul_of_nonneg_left _ (Scales.tau_pos q L n).le
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (by linarith only [heE j])
          (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
      _=Scales.tau q L n*(∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2)*
          (192*Cc k+135168*E):=by rw [←Finset.sum_mul,mul_assoc]
      _≤_:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMass (Scales.tau_pos q L n).le) hBound
  apply hWeighted.trans (hWeightedE.trans _)
  have hx:192*Cc k+135168*E≤135360*E:=by linarith only [hCc]
  have hz:=mul_le_mul_of_nonneg_left hx
    (mul_nonneg (Scales.tau_pos q L n).le
      (mul_nonneg (by norm_num:(0:ℝ)≤2) (Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)).le))
  convert! hz using 1; ring

end EulerLean.Patch.HierarchyMatchedLowerMeanPointGroupC1
