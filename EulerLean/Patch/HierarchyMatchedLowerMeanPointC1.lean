import EulerLean.Patch.HierarchyMatchedLowerMeanIncrementC1

/-!
# Actual intermediate and same-index donor mean-point comparison

Source printed50--51, the k<j<n and j=k terms in (5.16).
ONE prior factory retains the SAME original graph family and all outputs.
Current probability/first moments and actual unsigned-mean localization
precede both endpoint queries with distinct natural pole gaps.
No segment clearance, relative envelope, new clock or scale is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanPointC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1 HierarchyAlignedPositions
open scoped ENNReal Topology

/-- OUTPUT only: remaining common donor fields at the actual unsigned means. -/
def MeanPointData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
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
  (∀j k:Fin n,(k:ℕ)<j→∀t∈Icc (0:ℝ) T,t/Scales.tau q L j≤τStar→
    (∀l:Fin 4,
      ‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
        (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖/Scales.R L k≤
      (Scales.Gamma q L j/(Scales.R L k*Scales.R L j))*
        (16*Cc k t+32*Cc j t+32*Scales.positionRatio q L j*Dy j l t+
          67584*(Scales.a q L j/Scales.R L j)^2*D j l t)) ∧
    ‖(S 0 j t (c 0 k t)-S 0 j t (c 0 n t))-
      (S 1 j t (c 1 k t)-S 1 j t (c 1 n t))‖/Scales.R L k≤
      (Scales.Gamma q L j/(Scales.R L k*Scales.R L j))*
        (64*Cc k t+128*Cc j t+32*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l t)+
          67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l t))) ∧
  ∀k:Fin n,∀t∈Icc (0:ℝ) T,t/Scales.tau q L k≤τStar→
    (∀l:Fin 4,‖F 0 k l t (c 0 n t)-F 1 k l t (c 1 n t)‖/Scales.R L k≤
      (Scales.Gamma q L k/(Scales.R L k)^2)*
        (16*Cc k t+16*Scales.positionRatio q L k*Dy k l t+
          33792*(Scales.a q L k/Scales.R L k)^2*D k l t)) ∧
    ‖S 0 k t (c 0 n t)-S 1 k t (c 1 n t)‖/Scales.R L k≤
      (Scales.Gamma q L k/(Scales.R L k)^2)*
        (64*Cc k t+16*Scales.positionRatio q L k*(∑l:Fin 4,Dy k l t)+
          33792*(Scales.a q L k/Scales.R L k)^2*(∑l:Fin 4,D k l t))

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
        MeanPointData q L T κ Λ τStar ε μ n G :=by
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerMeanIncrementC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,?_⟩
  dsimp only [MeanPointData]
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
  have hCurrent (t:ℝ) (ht:t∈Icc (0:ℝ) T) (h:Fin 2) (m:ℕ) (hm:m≤N h) (l:Fin 4):
      MemLp (μ h m l t) 1 volume ∧ MemLp (μ h m l t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ h m l t y) ∧ (∫y:Plane,μ h m l t y)=1 ∧
      Integrable (fun y:Plane=>μ h m l t y • y) volume ∧
      b h m l t∈Metric.closedBall
        (TransportedCanonicalReference.reference (H h) (Ω h) t+(Scales.R L m:Plane)) (δ*Scales.R L m):=by
    have htH:t∈Icc (0:ℝ) (H h):=⟨ht.1,ht.2.trans (hTH h)⟩
    have hcur1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h m hm l) (h1 h m hm l) t htH).1
    have hcurTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      (hflow h) (htr h m hm l) (hTop h m hm l) t htH).1
    have hProb:=ActiveTransportTransfer.properties_of_original_transport
      ((hflow h).inverse_at t htH) (htr h m hm l t htH)
      (memLp_one_iff_integrable.mp (h1 h m hm l)) (hpos h m hm l)
    have hMass:(∫y:Plane,μ h m l t y)=1:=hProb.2.2.trans (hmass h m hm l)
    have hCenter:=SourceProbabilityCentroidBall.centroid_mem_closedBall hcur1 hcurTop hProb.2.1 hMass
      (mul_nonneg hδ (Scales.R_pos L m).le) (hcarrier h t ht m hm l)
    exact ⟨hcur1,hcurTop,hProb.2.1,hMass,hCenter.1,hCenter.2.2⟩
  have hMean (t:ℝ) (ht:t∈Icc (0:ℝ) T) (h:Fin 2) (m:ℕ) (hm:m≤N h):
      c h m t∈Metric.closedBall
        (TransportedCanonicalReference.reference (H h) (Ω h) t+(Scales.R L m:Plane)) (δ*Scales.R L m):=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (b h m · t)
      (fun l=>(hCurrent t ht h m hm l).2.2.2.2.2)
  have hFar (j:Fin n):4*Scales.a q L j≤Scales.R L j/2:=by
    have hσObs:σObs≤1:=by
      rw [←hMatched 0 0 ⟨le_rfl,hT.le⟩ j]
      exact hσhi 0 0 ⟨le_rfl,hT.le⟩ j (j.isLt.le.trans (hnN 0))
    have hηj:Scales.eta q L j≤1:=by
      have hh:Scales.eta q L j<σObs/4/16:=(hη j).trans hη0.2
      linarith only [hh,hσObs]
    have ha:Scales.a q L j≤Scales.d q L j:=
      (mul_le_mul_of_nonneg_left hηj (Scales.d_pos q L j).le).trans_eq (mul_one _)
    have hd:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq
      (Scales.L_pos_of_log_eight_le hL).le j
    have hh:=mul_le_mul_of_nonneg_right (Scales.exp_neg_L_le_one_eighth hL) (Scales.R_pos L j).le
    have hh':Scales.h L*Scales.R L j≤Scales.R L j/8:=
      hh.trans_eq (by ring)
    calc
      _≤4*(Scales.R L j/8):=mul_le_mul_of_nonneg_left (ha.trans (hd.trans hh')) (by norm_num)
      _=Scales.R L j/2:=by ring
  have hValue (j:Fin n) (l:Fin 4) (m:ℕ) (hmN:∀h,m≤N h) (hmj:m≠j)
      (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:t/Scales.tau q L j≤τStar):
      ‖F 0 j l t (c 0 m t)-F 1 j l t (c 1 m t)‖≤Scales.Gamma q L j*
        ((4/(max (Scales.R L m) (Scales.R L j)/2)^2)*
          ‖(c 0 m t-b 0 j l t)-(c 1 m t-b 1 j l t)‖+
          (4224*(Scales.a q L j)^2/(max (Scales.R L m) (Scales.R L j)/2)^3)*D j l t):=by
    have hGap (h:Fin 2):max (Scales.R L m) (Scales.R L j)/2≤‖c h m t-b h j l t‖:=
      StoppedHierarchySeparation.ball_gap hL hδ hδmax hmj
        (TransportedCanonicalReference.reference (H h) (Ω h) t) (c h m t) (b h j l t)
        (Metric.closedBall_subset_closedBall (by
          have hp:=mul_nonneg hδ (Scales.R_pos L m).le
          linarith only [hp]) (hMean t ht h m (hmN h)))
        (hCurrent t ht h j (j.isLt.le.trans (hnN h)) l).2.2.2.2.2
    have hEll:0<max (Scales.R L m) (Scales.R L j)/2:=
      half_pos ((Scales.R_pos L j).trans_le (le_max_right _ _))
    have hFar':4*Scales.a q L j≤max (Scales.R L m) (Scales.R L j)/2:=
      (hFar j).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
    have hτ:=Scales.tau_pos q L j
    have hs:t/Scales.tau q L j∈Icc (0:ℝ) (min (T/Scales.tau q L j) τStar):=
      ⟨div_nonneg ht.1 hτ.le,le_min (div_le_div_of_nonneg_right ht.2 hτ.le) hClock⟩
    have hp:=(hDonor j l).2.2.2.2 ⟨t/Scales.tau q L j,hs⟩
      (max (Scales.R L m) (Scales.R L j)/2) hEll hFar' (c 0 m t) (c 1 m t)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτ.ne'] using hGap 0)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτ.ne'] using hGap 1)
    dsimp only [HierarchyWienerPhysicalFieldComparisonC1.PhysicalComparison] at hp
    simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne'] at hp
    rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hVal,_,_⟩
    change ‖F 0 j l t (c 0 m t)-F 1 j l t (c 1 m t)‖≤|Scales.Gamma q L j*ε l| *
      ((4/(max (Scales.R L m) (Scales.R L j)/2)^2)*
        ‖(c 0 m t-b 0 j l t)-(c 1 m t-b 1 j l t)‖+
        (4224*(Scales.a q L j)^2/(max (Scales.R L m) (Scales.R L j)/2)^3)*D j l t) at hVal
    simpa only [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one] using hVal
  have hPosition (j:ℕ) (l:Fin 4) (m:ℕ) (t:ℝ):
      ‖(c 0 m t-b 0 j l t)-(c 1 m t-b 1 j l t)‖≤
        Scales.R L m*Cc m t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t:=by
    have hm:c 0 m t-c 1 m t=(c 0 n t-c 1 n t)+
        Scales.R L m • alignedCenterDifference L (cfg t) n m:=by
      dsimp only [alignedCenterDifference,centerDifference]
      rw [smul_smul,mul_inv_cancel₀ (Scales.R_pos L m).ne',one_smul]
      rw [←add_sub_assoc,add_comm (c 0 n t-c 1 n t),add_sub_cancel_right]
    have hj:=HierarchyAlignedPositions.position_difference q L (cfg t) n j l
    rw [add_assoc] at hj
    change b 0 j l t-b 1 j l t=(c 0 n t-c 1 n t)+_ at hj
    have he:(c 0 m t-b 0 j l t)-(c 1 m t-b 1 j l t)=
        Scales.R L m • alignedCenterDifference L (cfg t) n m-
          (Scales.R L j • alignedCenterDifference L (cfg t) n j+
            Scales.d q L j • (normalizedPosition q L (cfg t) 0 j l-normalizedPosition q L (cfg t) 1 j l)):=by
      rw [sub_sub_sub_comm,hm,hj,add_sub_add_left_eq_sub]
    rw [he]
    have hb:=(norm_sub_le
      (Scales.R L m • alignedCenterDifference L (cfg t) n m)
      (Scales.R L j • alignedCenterDifference L (cfg t) n j+
        Scales.d q L j • (normalizedPosition q L (cfg t) 0 j l-normalizedPosition q L (cfg t) 1 j l))).trans
      (add_le_add le_rfl (norm_add_le _ _))
    simpa only [norm_smul,Real.norm_of_nonneg (Scales.R_pos L m).le,
      Real.norm_of_nonneg (Scales.R_pos L j).le,Real.norm_of_nonneg (Scales.d_pos q L j).le,
      ←add_assoc] using hb
  have hPositionN (j:ℕ) (l:Fin 4) (t:ℝ):
      ‖(c 0 n t-b 0 j l t)-(c 1 n t-b 1 j l t)‖≤
        Scales.R L j*Cc j t+Scales.d q L j*Dy j l t:=by
    have hh:=hPosition j l n t
    simpa only [Cc,aligned_self,norm_zero,mul_zero,zero_add] using hh
  have hSumEq (h:Fin 2) (j:ℕ) (t:ℝ) (x:Plane):S h j t x=∑l:Fin 4,F h j l t x:=by
    dsimp only [S,HierarchyVelocitySplitting.configuration]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [F]
    rw [CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply]
  constructor
  · intro j k hkj t ht hClock
    have hRj:=Scales.R_pos L j
    have hRk:=Scales.R_pos L k
    have hΓj:=Scales.Gamma_pos q L j
    have hRjk:Scales.R L j≤Scales.R L k:=
      StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le hkj.le
    have hRnj:Scales.R L n≤Scales.R L j:=
      StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le j.isLt.le
    have hLabel (l:Fin 4):
        ‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
          (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖/Scales.R L k≤
        (Scales.Gamma q L j/(Scales.R L k*Scales.R L j))*
          (16*Cc k t+32*Cc j t+32*Scales.positionRatio q L j*Dy j l t+
            67584*(Scales.a q L j/Scales.R L j)^2*D j l t):=by
      have hkVal:=hValue j l k (fun h=>k.isLt.le.trans (hnN h)) (Nat.ne_of_lt hkj) t ht hClock
      have hnVal:=hValue j l n hnN (Nat.ne_of_gt j.isLt) t ht hClock
      rw [max_eq_left hRjk] at hkVal
      rw [max_eq_right hRnj] at hnVal
      have hD:0≤D j l t:=RegularLogRemainderDifference.wienerNorm_nonneg _ _ _
      have hK:=hkVal.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hPosition j l k t) (by positivity)) le_rfl)
        (Scales.Gamma_pos q L j).le)
      have hN:=hnVal.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hPositionN j l t) (by positivity)) le_rfl)
        (Scales.Gamma_pos q L j).le)
      have hTriangle:‖(F 0 j l t (c 0 k t)-F 0 j l t (c 0 n t))-
          (F 1 j l t (c 1 k t)-F 1 j l t (c 1 n t))‖≤
          ‖F 0 j l t (c 0 k t)-F 1 j l t (c 1 k t)‖+
            ‖F 0 j l t (c 0 n t)-F 1 j l t (c 1 n t)‖:=by
        rw [sub_sub_sub_comm]
        exact norm_sub_le _ _
      have hNum:(Scales.Gamma q L j*((4/(Scales.R L k/2)^2)*
            (Scales.R L k*Cc k t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
            (4224*(Scales.a q L j)^2/(Scales.R L k/2)^3)*D j l t)+
          Scales.Gamma q L j*((4/(Scales.R L j/2)^2)*
            (Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
            (4224*(Scales.a q L j)^2/(Scales.R L j/2)^3)*D j l t))/Scales.R L k=
          (Scales.Gamma q L j/(Scales.R L k*Scales.R L j))*
            (16*(Scales.R L j/Scales.R L k)*Cc k t+
              16*(1+(Scales.R L j/Scales.R L k)^2)*Cc j t+
              16*Scales.positionRatio q L j*(1+(Scales.R L j/Scales.R L k)^2)*Dy j l t+
              33792*(Scales.a q L j/Scales.R L j)^2*(1+(Scales.R L j/Scales.R L k)^3)*D j l t):=by
        dsimp only [Scales.positionRatio]
        field_simp [(Scales.R_pos L j).ne',(Scales.R_pos L k).ne']
        ring
      have hr:0≤Scales.R L j/Scales.R L k:=by positivity
      have hr1:Scales.R L j/Scales.R L k≤1:=(div_le_one (Scales.R_pos L k)).mpr hRjk
      have hr2:(Scales.R L j/Scales.R L k)^2≤1:=pow_le_one₀ hr hr1
      have hr3:(Scales.R L j/Scales.R L k)^3≤1:=pow_le_one₀ hr hr1
      have hPre:=div_le_div_of_nonneg_right (hTriangle.trans (add_le_add hK hN)) hRk.le
      rw [hNum] at hPre
      apply hPre.trans
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hΓj.le (mul_nonneg hRk.le hRj.le))
      have hCoef1:16*(Scales.R L j/Scales.R L k)≤16:=by
        exact (mul_le_mul_of_nonneg_left hr1 (by norm_num)).trans_eq (mul_one _)
      have hCoef2:16*(1+(Scales.R L j/Scales.R L k)^2)≤32:=by
        calc
          _≤16*(1+1):=mul_le_mul_of_nonneg_left (add_le_add le_rfl hr2) (by norm_num)
          _=32:=by norm_num
      have hρ:0≤Scales.positionRatio q L j:=by
        dsimp only [Scales.positionRatio]
        exact div_nonneg (Scales.d_pos q L j).le hRj.le
      have hCoef3:16*Scales.positionRatio q L j*(1+(Scales.R L j/Scales.R L k)^2)≤
          32*Scales.positionRatio q L j:=by
        calc
          _≤(16*Scales.positionRatio q L j)*(1+1):=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hr2) (mul_nonneg (by norm_num) hρ)
          _=32*Scales.positionRatio q L j:=by ring
      have hCoef4:33792*(Scales.a q L j/Scales.R L j)^2*(1+(Scales.R L j/Scales.R L k)^3)≤
          67584*(Scales.a q L j/Scales.R L j)^2:=by
        calc
          _≤(33792*(Scales.a q L j/Scales.R L j)^2)*(1+1):=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hr3) (mul_nonneg (by norm_num) (sq_nonneg _))
          _=67584*(Scales.a q L j/Scales.R L j)^2:=by ring
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hCoef1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hCoef2 (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hCoef3 (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hCoef4 hD)
    refine ⟨hLabel,?_⟩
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
      _≤∑l:Fin 4,(Scales.Gamma q L j/(Scales.R L k*Scales.R L j))*
          (16*Cc k t+32*Cc j t+32*Scales.positionRatio q L j*Dy j l t+
            67584*(Scales.a q L j/Scales.R L j)^2*D j l t):=Finset.sum_le_sum fun l _=>hLabel l
      _= _:=by
        simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        ring
  · intro k t ht hClock
    have hRnk:Scales.R L n≤Scales.R L k:=
      StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le k.isLt.le
    have hLabel (l:Fin 4):‖F 0 k l t (c 0 n t)-F 1 k l t (c 1 n t)‖/Scales.R L k≤
        (Scales.Gamma q L k/(Scales.R L k)^2)*
          (16*Cc k t+16*Scales.positionRatio q L k*Dy k l t+
            33792*(Scales.a q L k/Scales.R L k)^2*D k l t):=by
      have hh:=hValue k l n hnN (Nat.ne_of_gt k.isLt) t ht hClock
      rw [max_eq_right hRnk] at hh
      have hp:=hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hPositionN k l t) (by positivity)) le_rfl)
        (Scales.Gamma_pos q L k).le)
      apply (div_le_div_of_nonneg_right hp (Scales.R_pos L k).le).trans_eq
      dsimp only [Scales.positionRatio]
      field_simp [(Scales.R_pos L k).ne']
      ring
    refine ⟨hLabel,?_⟩
    have hSum:‖S 0 k t (c 0 n t)-S 1 k t (c 1 n t)‖≤
        ∑l:Fin 4,‖F 0 k l t (c 0 n t)-F 1 k l t (c 1 n t)‖:=by
      simp only [hSumEq,←Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    calc
      _≤(∑l:Fin 4,‖F 0 k l t (c 0 n t)-F 1 k l t (c 1 n t)‖)/Scales.R L k:=
        div_le_div_of_nonneg_right hSum (Scales.R_pos L k).le
      _=∑l:Fin 4,‖F 0 k l t (c 0 n t)-F 1 k l t (c 1 n t)‖/Scales.R L k:=Finset.sum_div _ _ _
      _≤∑l:Fin 4,(Scales.Gamma q L k/(Scales.R L k)^2)*
          (16*Cc k t+16*Scales.positionRatio q L k*Dy k l t+
            33792*(Scales.a q L k/Scales.R L k)^2*D k l t):=Finset.sum_le_sum fun l _=>hLabel l
      _= _:=by
        simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        ring

end EulerLean.Patch.HierarchyMatchedLowerMeanPointC1
