import EulerLean.Patch.HierarchyMatchedLowerFullGradientCouplingC1
import EulerLean.Patch.HierarchyUpperNeutralNormalizedC1

/-!
# Actual own-cutoff neutral tails in the full nonself-gradient coupling

Source printed45--49, before the coupled relative estimate. ONE parent
retains its entire ordinary header, constants and SAME graph family.
Current probabilities and first moments precede whole receiver-ball
localization. Actual neutral-tail rows and derivatives precede the raw
infinity bounds, finiteness and real conversion. BOTH original tails,
THREE companions and every donor's original graph ages are retained.
No moment envelope, current-zero impulse or proportional forcing law is
assumed or concluded; this is an actual current-moment bound.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerNeutralTailCouplingC1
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

/-- OUTPUT only: literal own-tail moments bound both raw tails and actual full A. -/
def NeutralTailCouplingData (q L T κ Λ σObs τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  ε=ConfigurationField.strength→∀(k:Fin n)(i:Fin 4),∀t∈Icc (0:ℝ) T,
    (∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let d:=Scales.d q L k
    let τn:=Scales.tau q L n
    let bp:=fun h u=>center (μ h k i u)
    let Vp:=fun h u=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l u)
    let A:=TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0) (Vp 1) (bp 0) (bp 1) t
    let ρ:=fun h l=>μ h n l t
    let tail:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ε (μ h) t
    let mp:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (d*(σObs/4)))
    let AT:=fun h=>eLpNorm (fun w=>fderiv ℝ (tail h) (bp h t+w)) ⊤ mp
    let b:=fun h j l=>center (μ h j l t)
    let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*ConfigurationField.strength l)
      (fun l=>μ h j l t)
    let I:=fun h j=>∫y:Plane,ω h j y • y
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑l:Fin 4,variance (μ h j l t)
    let J:=fun h=>Finset.Ico (n+1) (N h+1)
    let bound:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
      96*(τn/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
    let rhs:=256*τn*Scales.h L^Scales.beta q*
        HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 t) (bp 1 t)+
      16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
      1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
    (∀h:Fin 2,(∀j∈J h,0≤B h j) ∧ 0≤bound h ∧
      AT h≤ENNReal.ofReal (bound h/τn) ∧ AT h<⊤ ∧ τn*(AT h).toReal≤bound h) ∧
    τn*A≤τn*lowerRhs q L κ Λ σObs ε μ G k i t+rhs+bound 0+bound 1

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
        (∀k:Fin n,MeanRemainderWeightsData q L T κ Λ R M C σObs τStar N ε μ n k (G k)) ∧
        FullGradientCouplingData q L T κ Λ σObs τStar N ε μ n G ∧
        NeutralTailCouplingData q L T κ Λ σObs τStar N ε μ n G :=by
  obtain ⟨Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerFullGradientCouplingC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,?_⟩
  dsimp only [NeutralTailCouplingData]
  intro hCanonical k i t ht hClock
  subst ε
  let d:=Scales.d q L k
  let τn:=Scales.tau q L n
  let r:=d*(σObs/4)
  let bp:=fun h u=>center (μ h k i u)
  let Vp:=fun h u=>HierarchyVelocitySplitting.nonself q L (N h) k i ConfigurationField.strength (fun j l=>μ h j l u)
  let A:=TranslatedGradientDifference.norm r (Vp 0) (Vp 1) (bp 0) (bp 1) t
  let ρ:=fun h l=>μ h n l t
  let tail:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ConfigurationField.strength (μ h) t
  let mp:Measure Plane:=volume.restrict (Metric.ball (0:Plane) r)
  let AT:=fun h=>eLpNorm (fun w=>fderiv ℝ (tail h) (bp h t+w)) ⊤ mp
  let b:=fun h j l=>center (μ h j l t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let ω:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*ConfigurationField.strength l)
    (fun l=>μ h j l t)
  let I:=fun h j=>∫y:Plane,ω h j y • y
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑l:Fin 4,variance (μ h j l t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let bound:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
    96*(τn/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let rhs:=256*τn*Scales.h L^Scales.beta q*
      HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 t) (bp 1 t)+
    16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
    1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  have hd:0<d:=Scales.d_pos q L k
  have hτn:0<τn:=Scales.tau_pos q L n
  have hr:0<r:=mul_pos hd (div_pos hObs (by norm_num))
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  have hσHi:σObs≤1:=by
    simpa only [hMatched 0 t ht k] using hσhi 0 t ht k (hkN 0)
  have hObsMargin:Scales.h L*σObs/4≤δ:=by
    calc
      _≤Scales.h L/4:=div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hσHi (Scales.h_pos L).le) (by norm_num)
      _≤Scales.h L/2:=div_le_div_of_nonneg_left (Scales.h_pos L).le (by norm_num) (by norm_num)
      _≤δ:=hMargin
  have hrMacro:r≤δ*Scales.R L k:=by
    convert NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le hObs.le hObsMargin k using 1;ring
  have htH (h:Fin 2):t∈Icc (0:ℝ) (H h):=⟨ht.1,ht.2.trans (hTH h)⟩
  let Z:=fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t
  have hCenter (h:Fin 2):Integrable (fun y:Plane=>μ h k i t y • y) volume ∧
      bp h t∈Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
    have hp:=IntervalClusterEnergy.transported_patch_properties (hT.trans_le (hTH h)) (hflow h)
      (htr h k (hkN h) i) (h1 h k (hkN h) i) (hTop h k (hkN h) i)
      (hpos h k (hkN h) i) (hmass h k (hkN h) i) (t:=t) (htH h)
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      (mul_nonneg hδ (Scales.R_pos L k).le) (hcarrier h t ht k (hkN h) i)
    exact ⟨hh.1,hh.2.2⟩
  have hMacro (h:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):
      bp h t+w∈Metric.closedBall (Z h+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    have hw':‖w‖≤r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    have hb':‖bp h t-(Z h+(Scales.R L k:Plane))‖≤δ*Scales.R L k:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using (hCenter h).2
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm,add_sub_right_comm]
    exact (norm_add_le _ _).trans ((add_le_add hb' (hw'.trans hrMacro)).trans_eq (by ring))
  have hActual (h:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):=
    HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ hδmax k.isLt.le (hflow h) (μ h) (μ0 h)
      (htr h) (h1 h) (hTop h) (hpos h) (hmass h) t (htH h) (Z h) (bp h t+w)
      (hcarrier h t ht) (hMacro h w hw)
  have hZero:(0:Plane)∈Metric.closedBall (0:Plane) r:=by
    simpa only [Metric.mem_closedBall,dist_self] using hr.le
  have hB (h:Fin 2):∀j∈J h,0≤B h j:=(hActual h 0 hZero).2.2.1
  have hPoint (h:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):
      τn*‖fderiv ℝ (tail h) (bp h t+w)‖≤bound h:=(hActual h w hw).2.2.2.2.1
  have hBound (h:Fin 2):0≤bound h:=by
    have hSI:0≤∑j∈J h,‖I h j‖:=Finset.sum_nonneg (fun j _=>norm_nonneg _)
    have hSB:0≤∑j∈J h,Scales.Gamma q L j*B h j:=Finset.sum_nonneg
      (fun j hj=>mul_nonneg (Scales.Gamma_pos q L j).le (hB h j hj))
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hτn.le (pow_pos (Scales.R_pos L n) 3).le)) hSI)
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hτn.le (pow_pos (Scales.R_pos L n) 4).le)) hSB)
  have hRaw (h:Fin 2):AT h≤ENNReal.ofReal (bound h/τn):=by
    change eLpNorm (fun w=>fderiv ℝ (tail h) (bp h t+w)) ⊤ mp≤ENNReal.ofReal (bound h/τn)
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    exact (le_div_iff₀ hτn).mpr (by simpa only [mul_comm] using hPoint h w (Metric.ball_subset_closedBall hw))
  have hFinite (h:Fin 2):AT h<⊤:=(hRaw h).trans_lt ENNReal.ofReal_lt_top
  have hReal (h:Fin 2):τn*(AT h).toReal≤bound h:=by
    have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRaw h)
    rw [ENNReal.toReal_ofReal (div_nonneg (hBound h) hτn.le)] at hh
    exact (mul_le_mul_of_nonneg_left hh hτn.le).trans_eq (mul_div_cancel₀ _ hτn.ne')
  refine ⟨fun h=>⟨hB h,hBound h,hRaw h,hFinite h,hReal h⟩,?_⟩
  have hFullBound:τn*A≤τn*lowerRhs q L κ Λ σObs ConfigurationField.strength μ G k i t+rhs+
      τn*((AT 0).toReal+(AT 1).toReal):=(hFull rfl k i t ht hClock).2.2.2
  calc
    _≤τn*lowerRhs q L κ Λ σObs ConfigurationField.strength μ G k i t+rhs+
        τn*((AT 0).toReal+(AT 1).toReal):=hFullBound
    _=(τn*lowerRhs q L κ Λ σObs ConfigurationField.strength μ G k i t+rhs)+
        τn*(AT 0).toReal+τn*(AT 1).toReal:=by ring
    _≤_:=add_le_add (add_le_add le_rfl (hReal 0)) (hReal 1)

end EulerLean.Patch.HierarchyMatchedLowerNeutralTailCouplingC1
