import EulerLean.Patch.HierarchyMatchedLowerMeanRemainderWeightsC1
import EulerLean.Patch.HierarchyNthSourceGradientRawNormC1

/-!
# Actual full nonself-gradient coupling on the original source clocks

Source printed48--51. ONE parent retains its entire graph family and
all original outputs. Genuine stopped geometry supplies the whole
physical receiver ball; actual partial raw finiteness precedes the
Minkowski conversion. The lower field retains three companions, the nth
source all four tags, and the two original tails remain distinct.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerFullGradientCouplingC1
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

/-- OUTPUT only: genuine raw scaling/split and the literal physical full-A bound. -/
def FullGradientCouplingData (q L T κ Λ σObs τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  ε=ConfigurationField.strength→∀(k:Fin n)(i:Fin 4),∀t∈Icc (0:ℝ) T,
    (∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let R:=σObs/4
    let s:=t/τ
    let bp:=fun h u=>center (μ h k i u)
    let Vp:=fun h u=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l u)
    let Vn:=fun h=>velocity 0 τ d (Vp h)
    let bn:=fun h v=>center (density d 1 (μ h k i (time 0 τ v)))
    let Fp:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (bp 0) (bp 1) t
    let Fn:=TranslatedGradientDifference.field (Vn 0) (Vn 1) (bn 0) (bn 1) s
    let mp:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (d*R))
    let mn:Measure Plane:=volume.restrict (Metric.ball (0:Plane) R)
    let A:=TranslatedGradientDifference.norm (d*R) (Vp 0) (Vp 1) (bp 0) (bp 1) t
    let Δ:=TranslatedGradientDifference.norm R (Vn 0) (Vn 1) (bn 0) (bn 1) s
    let ρ:=fun h l=>μ h n l t
    let tail:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ε (μ h) t
    let AT:=fun h=>eLpNorm (fun w=>fderiv ℝ (tail h) (bp h t+w)) ⊤ mp
    let rhs:=256*τn*Scales.h L^Scales.beta q*
        HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 t) (bp 1 t)+
      16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
      1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
    (MemLp Fp ⊤ mp ∧ MemLp Fn ⊤ mn ∧ eLpNorm Fp ⊤ mp<⊤ ∧ eLpNorm Fn ⊤ mn<⊤ ∧
      eLpNorm Fn ⊤ mn=ENNReal.ofReal τ*eLpNorm Fp ⊤ mp ∧ Δ=τ*A) ∧
    HierarchyNonselfGradientNormSplitC1.Bounds q L R k n N i ε μ s ∧
    HierarchyNthSourceGradientRawNormC1.Bounds q L R k n i μ s ∧
    τn*A≤τn*lowerRhs q L κ Λ σObs ε μ G k i t+rhs+τn*((AT 0).toReal+(AT 1).toReal)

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
        FullGradientCouplingData q L T κ Λ σObs τStar N ε μ n G  :=by
  obtain ⟨Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerMeanRemainderWeightsC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,?_⟩
  dsimp only [FullGradientCouplingData]
  intro hCanonical k i t ht hClock
  subst ε
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let R:=σObs/4
  let s:=t/τ
  let bp:=fun h u=>center (μ h k i u)
  let Vp:=fun h u=>HierarchyVelocitySplitting.nonself q L (N h) k i ConfigurationField.strength (fun j l=>μ h j l u)
  let Vn:=fun h=>velocity 0 τ d (Vp h)
  let bn:=fun h v=>center (density d 1 (μ h k i (time 0 τ v)))
  let Fp:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (bp 0) (bp 1) t
  let Fn:=TranslatedGradientDifference.field (Vn 0) (Vn 1) (bn 0) (bn 1) s
  let mp:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (d*R))
  let mn:Measure Plane:=volume.restrict (Metric.ball (0:Plane) R)
  let A:=TranslatedGradientDifference.norm (d*R) (Vp 0) (Vp 1) (bp 0) (bp 1) t
  let ρ:=fun h l=>μ h n l t
  let low:=fun h=>HierarchyVelocitySplitting.nonself q L (n-1) k i ConfigurationField.strength (fun j l=>μ h j l t)
  let mid:=fun h=>HierarchyVelocitySplitting.configuration q L ConfigurationField.strength (fun j l=>μ h j l t) n
  let tail:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n ConfigurationField.strength (μ h) t
  let AF:=eLpNorm Fp ⊤ mp
  let AL:=eLpNorm (fun w=>fderiv ℝ (low 0) (bp 0 t+w)-fderiv ℝ (low 1) (bp 1 t+w)) ⊤ mp
  let AN:=eLpNorm (fun w=>fderiv ℝ (mid 0) (bp 0 t+w)-fderiv ℝ (mid 1) (bp 1 t+w)) ⊤ mp
  let AT:=fun h=>eLpNorm (fun w=>fderiv ℝ (tail h) (bp h t+w)) ⊤ mp
  let rhs:=256*τn*Scales.h L^Scales.beta q*
      HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 t) (bp 1 t)+
    16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
    1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  have hd:0<d:=Scales.d_pos q L k
  have hτ:0<τ:=Scales.tau_pos q L k
  have hτn:0<τn:=Scales.tau_pos q L n
  have hkN (h:Fin 2):(k:ℕ)≤N h:=k.isLt.le.trans (hnN h)
  have hσHi:σObs≤1:=by
    simpa only [hMatched 0 t ht k] using hσhi 0 t ht k (hkN 0)
  have hMarginObs:Scales.h L*σObs/4≤δ:=by
    calc
      _≤Scales.h L/4:=div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hσHi (Scales.h_pos L).le) (by norm_num)
      _≤Scales.h L/2:=div_le_div_of_nonneg_left (Scales.h_pos L).le (by norm_num) (by norm_num)
      _≤δ:=hMargin
  have hrMacro:d*R≤δ*Scales.R L k:=by
    convert NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le hObs.le hMarginObs k using 1;ring
  have hComp:d*R+σObs*d/32<σObs*d:=by
    calc
      _=(1/4+1/32:ℝ)*(σObs*d):=by dsimp only [R];ring
      _<1*(σObs*d):=mul_lt_mul_of_pos_right (by norm_num) (mul_pos hObs hd)
      _=σObs*d:=one_mul _
  have hQuery (h:Fin 2):time 0 τ s∈Icc (0:ℝ) (H h):=by
    simpa only [time,zero_add,τ,s,mul_div_cancel₀ _ hτ.ne'] using ⟨ht.1,ht.2.trans (hTH h)⟩
  have hSepQuery (h:Fin 2):∀l∈Finset.univ.erase i,σObs*d≤
      ‖center (μ h k i (time 0 τ s))-center (μ h k l (time 0 τ s))‖:=by
    simpa only [hMatched h t ht k,time,zero_add,s,mul_div_cancel₀ _ hτ.ne',TransportMoment.centroid,CorrectedEnergyStatic.center] using
      hsep h t ht k (hkN h) i
  have hLocalQuery (h:Fin 2):∀l∈Finset.univ.erase i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (center (μ h k l (time 0 τ s))) (σObs*d/32)→μ h k l (time 0 τ s) y=0:=by
    intro l _
    simpa only [hMatched h t ht k,time,zero_add,s,mul_div_cancel₀ _ hτ.ne',TransportMoment.centroid,CorrectedEnergyStatic.center] using
      hLocal h t ht k (hkN h) l
  have hCarrierQuery (h:Fin 2) (j:ℕ) (hj:j≤N h) (l:Fin 4):∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference (H h) (Ω h) t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ h j l (time 0 τ s) y=0:=by
    simpa only [time,zero_add,τ,s,mul_div_cancel₀ _ hτ.ne'] using hcarrier h t ht j hj l
  have hSplit:=HierarchyNonselfGradientNormSplitC1.at_time hL hδ hδmax
    (show 0<R from div_pos hObs (by norm_num)) hrMacro hComp k.isLt N hnN i ConfigurationField.strength
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass s hQuery
    (fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t) hCarrierQuery hSepQuery hLocalQuery
  have hNth:=HierarchyNthSourceGradientRawNormC1.at_time hq hL hScale hδ hδmax
    (show 0<R from div_pos hObs (by norm_num)) hrMacro hComp k.isLt N hnN i
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass s hQuery
    (fun h=>TransportedCanonicalReference.reference (H h) (Ω h) t) hCarrierQuery hSepQuery hLocalQuery
  have hs:s∈Icc (0:ℝ) (min (T/τ) τStar):=
    ⟨div_nonneg ht.1 hτ.le,le_min (div_le_div_of_nonneg_right ht.2 hτ.le) (hClock k)⟩
  have hNative:= (hPhysical k i).1 s hs
  have hNativeRaw:MemLp Fp ⊤ mp ∧ MemLp Fn ⊤ mn ∧ eLpNorm Fp ⊤ mp<⊤ ∧ eLpNorm Fn ⊤ mn<⊤ ∧
      eLpNorm Fn ⊤ mn=ENNReal.ofReal τ*eLpNorm Fp ⊤ mp ∧
      TranslatedGradientDifference.norm R (Vn 0) (Vn 1) (bn 0) (bn 1) s=τ*A:=by
    simpa only [Fp,Fn,Vp,Vn,bp,bn,mp,mn,R,A,d,τ,s,
      MaterialDiskForcingTime.firstMoment,CorrectedEnergyStatic.center,mul_div_cancel₀ _ hτ.ne'] using hNative
  refine ⟨hNativeRaw,hSplit,hNth,?_⟩
  have hParts:=hSplit
  rcases hParts with ⟨_,_,_,_,_,_,_,hALfin,hANfin,hATfin,hRaw,_⟩
  have hRawSplit:AF≤AL+AN+(AT 0+AT 1):=by
    simpa only [time,zero_add,τ,s,mul_div_cancel₀ _ hτ.ne'] using hRaw
  have hALF:AL<⊤:=by simpa only [time,zero_add,τ,s,mul_div_cancel₀ _ hτ.ne'] using hALfin
  have hANF:AN<⊤:=by simpa only [time,zero_add,τ,s,mul_div_cancel₀ _ hτ.ne'] using hANfin
  have hATF (h:Fin 2):AT h<⊤:=by
    simpa only [time,zero_add,τ,s,mul_div_cancel₀ _ hτ.ne'] using hATfin h
  have hSumAB:(AL+AN)≠⊤:=ENNReal.add_ne_top.mpr ⟨hALF.ne,hANF.ne⟩
  have hSumT:(AT 0+AT 1)≠⊤:=ENNReal.add_ne_top.mpr ⟨(hATF 0).ne,(hATF 1).ne⟩
  have hReal:AF.toReal≤AL.toReal+AN.toReal+((AT 0).toReal+(AT 1).toReal):=by
    have hh:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSumAB,hSumT⟩) hRawSplit
    rw [ENNReal.toReal_add hSumAB hSumT,ENNReal.toReal_add hALF.ne hANF.ne,
      ENNReal.toReal_add (hATF 0).ne (hATF 1).ne] at hh
    exact hh
  have hLow:=hReceiver k i t ht hClock
  rcases hLow with ⟨_,_,_,_,_,hLowReal⟩
  have hLower:AL.toReal≤lowerRhs q L κ Λ σObs ConfigurationField.strength μ G k i t:=hLowReal
  have hNthParts:=hNth
  rcases hNthParts with ⟨_,_,_,_,_,_,_,hNthReal⟩
  have hFine:τn*AN.toReal≤rhs:=by
    simp only [time,zero_add,τ,s,mul_div_cancel₀ _ hτ.ne'] at hNthReal
    have hMid (h:Fin 2):HierarchyVelocitySplitting.configuration q L ConfigurationField.strength
        (fun _ l=>μ h n l t) n=mid h:=by
      funext x
      rfl
    rw [hMid 0,hMid 1] at hNthReal
    exact hNthReal
  calc
    τn*A≤τn*(AL.toReal+AN.toReal+((AT 0).toReal+(AT 1).toReal)):=by
      exact mul_le_mul_of_nonneg_left hReal hτn.le
    _=τn*AL.toReal+τn*AN.toReal+τn*((AT 0).toReal+(AT 1).toReal):=by ring
    _≤τn*lowerRhs q L κ Λ σObs ConfigurationField.strength μ G k i t+rhs+
        τn*((AT 0).toReal+(AT 1).toReal):=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLower hτn.le) hFine) le_rfl

end EulerLean.Patch.HierarchyMatchedLowerFullGradientCouplingC1
