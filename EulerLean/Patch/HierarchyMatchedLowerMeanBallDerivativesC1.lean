import EulerLean.Patch.HierarchyMatchedLowerMeanPointC1
import EulerLean.Patch.HierarchySourceMeanBallGapC1
import EulerLean.Patch.HierarchyExteriorHessian
import EulerLean.Patch.SeparatedCanonicalAllDerivatives

/-!
# Actual matched-source derivatives on whole receiving mean balls

Source printed51, before observing-average restoration. ONE retained
factory preserves every graph and ordinary datum. Original transport
supplies current probabilities and first moments before actual whole-ball
active and centroid clearances. Existing off-source calculus derives
ambient C2 and the sharp physical Hessian cap; the SAME graph's order-two
comparison controls genuine common-offset Hessian differences.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerMeanBallDerivativesC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyAlignedPositions
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-- OUTPUT only: actual C2, sharp Hessians and their SAME-offset discrepancy. -/
def MeanBallDerivativeData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let b:=fun h j l t=>CorrectedEnergyStatic.center (μ h j l t)
  let c:=fun h j t=>HierarchyAlignedPositions.center (fun h j l=>b h j l t) h j
  let Cc:=fun j t=>‖alignedCenterDifference L (fun h j l=>b h j l t) n j‖
  let Dy:=fun j l t=>‖normalizedPosition q L (fun h j l=>b h j l t) 0 j l-
    normalizedPosition q L (fun h j l=>b h j l t) 1 j l‖
  let F:=fun h j l t=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  ∀j:Fin n,∀k:ℕ,k≤n→k≠j→∀t∈Icc (0:ℝ) T,t/Scales.tau q L j≤τStar→
    let ell:=max (Scales.R L k) (Scales.R L j)/2
    (∀l:Fin 4,∀h:Fin 2,∀x∈Metric.closedBall (c h k t) (2*Scales.d q L k),
      ContDiffAt ℝ 2 (F h j l t) x ∧
      ‖fderiv ℝ (fderiv ℝ (F h j l t)) x‖≤2*Scales.Gamma q L j/ell^3) ∧
    ∀l:Fin 4,∀z∈Metric.closedBall (0:Plane) (2*Scales.d q L k),
      ‖fderiv ℝ (fderiv ℝ (F 0 j l t)) (c 0 k t+z)-
        fderiv ℝ (fderiv ℝ (F 1 j l t)) (c 1 k t+z)‖≤
      Scales.Gamma q L j*((96/ell^4)*
        (Scales.R L k*Cc k t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
        (8448*(Scales.a q L j)^2/ell^5)*D j l t)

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
        MeanBallDerivativeData q L T κ Λ τStar ε μ n G :=by
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerMeanPointC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,?_⟩
  dsimp only [MeanBallDerivativeData]
  let b:=fun h j l t=>CorrectedEnergyStatic.center (μ h j l t)
  let cfg:=fun t h j l=>b h j l t
  let c:=fun h j t=>HierarchyAlignedPositions.center (cfg t) h j
  let Cc:=fun j t=>‖alignedCenterDifference L (cfg t) n j‖
  let Dy:=fun j l t=>‖normalizedPosition q L (cfg t) 0 j l-normalizedPosition q L (cfg t) 1 j l‖
  let F:=fun h j l t=>canonicalVelocity (fun w=>(Scales.Gamma q L j*ε l)*μ h j l t w)
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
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
  intro j k hkn hkj t ht hClock
  let ell:=max (Scales.R L k) (Scales.R L j)/2
  have hell:0<ell:=half_pos ((Scales.R_pos L j).trans_le (le_max_right _ _))
  have htH:∀h,t∈Icc (0:ℝ) (H h):=fun h=>⟨ht.1,ht.2.trans (hTH h)⟩
  have hkN:∀h,k≤N h:=fun h=>hkn.trans (hnN h)
  have hjN:∀h,(j:ℕ)≤N h:=fun h=>j.isLt.le.trans (hnN h)
  have hGeometry:=HierarchySourceMeanBallGapC1.at_time hq hL hδ hδmax hMargin
    hflow μ μ0 htr h1 hTop hpos hmass t htH
    (fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t)
    (fun h m hm l=>hcarrier h t ht m hm l)
  have hActive (h:Fin 2) (l:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (c h k t) (2*Scales.d q L k)):
      ∀ᵐy∂(volume:Measure Plane),μ h j l t y≠0→ell≤‖x-y‖:=
    (hGeometry.2.2 k j hkj hkN hjN h x hx).2 l
  have hGap (h:Fin 2) (l:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (c h k t) (2*Scales.d q L k)):
      ell≤‖x-b h j l t‖:=(hGeometry.2.2 k j hkj hkN hjN h x hx).1 l
  refine ⟨?_,?_⟩
  · intro l h x hx
    have hp:=hGeometry.1 h j (hjN h) l
    have hI:=memLp_one_iff_integrable.mp hp.1
    have hs:=SeparatedCanonicalAllDerivatives.all_orders hI hp.2.2.1 hp.2.2.2.1
      hell (hActive h l x hx) 0
    have hh:=HierarchyExteriorHessian.canonical_hessian_bound hI hp.2.2.1 hp.2.2.2.1
      hell (hActive h l x hx)
    have he:F h j l t=(Scales.Gamma q L j*ε l) • canonicalVelocity (μ h j l t):=
      CanonicalHierarchyComponent.canonical_mul _ _
    refine ⟨?_,?_⟩
    · change ContDiffAt ℝ 2 (F h j l t) x
      rw [he]
      have hs2:ContDiffAt ℝ 2 (canonicalVelocity (μ h j l t)) x:=
        hs.2.2.1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
      change ContDiffAt ℝ 2 (fun y=>(Scales.Gamma q L j*ε l) • canonicalVelocity (μ h j l t) y) x
      exact hs2.const_smul _
    · change ‖fderiv ℝ (fderiv ℝ (F h j l t)) x‖≤2*Scales.Gamma q L j/ell^3
      rw [he,fderiv_const_smul_field,fderiv_const_smul_field,Pi.smul_apply,norm_smul,
        Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one]
      exact (mul_le_mul_of_nonneg_left hh.2.2 (Scales.Gamma_pos q L j).le).trans_eq (by ring)
  · intro l z hz
    have hzH (h:Fin 2):c h k t+z∈Metric.closedBall (c h k t) (2*Scales.d q L k):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    have hFar':4*Scales.a q L j≤ell:=(hFar j).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
    have hτ:=Scales.tau_pos q L j
    have hs:t/Scales.tau q L j∈Icc (0:ℝ) (min (T/Scales.tau q L j) τStar):=
      ⟨div_nonneg ht.1 hτ.le,le_min (div_le_div_of_nonneg_right ht.2 hτ.le) hClock⟩
    have hp:=(hDonor j l).2.2.2.2 ⟨t/Scales.tau q L j,hs⟩ ell hell hFar'
      (c 0 k t+z) (c 1 k t+z)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτ.ne'] using hGap 0 l _ (hzH 0))
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτ.ne'] using hGap 1 l _ (hzH 1))
    dsimp only [HierarchyWienerPhysicalFieldComparisonC1.PhysicalComparison] at hp
    simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne'] at hp
    rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh⟩
    change ‖fderiv ℝ (fderiv ℝ (F 0 j l t)) (c 0 k t+z)-
        fderiv ℝ (fderiv ℝ (F 1 j l t)) (c 1 k t+z)‖≤
      |Scales.Gamma q L j*ε l| *((96/ell^4)*
        ‖(c 0 k t+z-b 0 j l t)-(c 1 k t+z-b 1 j l t)‖+
        (8448*(Scales.a q L j)^2/ell^5)*D j l t) at hh
    have hCancel:(c 0 k t+z-b 0 j l t)-(c 1 k t+z-b 1 j l t)=
        (c 0 k t-b 0 j l t)-(c 1 k t-b 1 j l t):=by
      rw [add_sub_right_comm (c 0 k t) z (b 0 j l t),
        add_sub_right_comm (c 1 k t) z (b 1 j l t),add_sub_add_right_eq_sub]
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one,hCancel] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hPosition j l k t) (by positivity)) le_rfl)
      (Scales.Gamma_pos q L j).le)

end EulerLean.Patch.HierarchyMatchedLowerMeanBallDerivativesC1
