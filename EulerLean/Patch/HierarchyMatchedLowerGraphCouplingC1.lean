import EulerLean.Patch.HierarchyMatchedLowerCenteredFieldC1
import Mathlib.Topology.Algebra.Order.Field

/-! Actual original-clock lower-graph evolution coupled to current source moments.
Source printed45,48--49. ONE450/SAME G and all original outputs are retained.
The existing terminal clamp is used only for right-Dini endpoint control.
No supplied coupling law, current-zero impulse, phase or age reset. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerGraphCouplingC1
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

open HierarchyMatchedLowerCenteredFieldC1

/-- OUTPUT only: true graph clock, zero, continuity and actual current coupled slope. -/
def GraphCouplingData (q L T κ Λ σObs τStar C:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  ∀(k:Fin n)(i:Fin 4),
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let Hk:=min (T/τ) τStar
    let modes:=fun s=>coefficients (weight (κ/4) 1)
      (G k i 0 (s/(Scales.eta q L k)^2)-G k i 1 (s/(Scales.eta q L k)^2))
    let D:=WienerTerminalDini.terminalNorm κ Λ (κ/2) Hk 1 modes
    let E:=fun t=>D (t/τ)
    ContinuousOn E (Icc 0 (τ*Hk)) ∧ E 0=0 ∧
    (∀t∈Icc (0:ℝ) (τ*Hk),E t=wienerNorm (κ/2-Λ*(t/τ)) 1 (modes (t/τ))) ∧
    (ε=ConfigurationField.strength→∀t∈Icc (0:ℝ) T,
      (∀j:Fin n,t/Scales.tau q L j≤τStar)→
      let bp:=fun h u=>center (μ h k i u)
      let ρ:=fun h l=>μ h n l t
      let b:=fun h j l=>center (μ h j l t)
      let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
      let ω:=fun h j=>ClusterEnergy.vorticity
        (fun l=>Scales.Gamma q L j*ConfigurationField.strength l) (fun l=>μ h j l t)
      let I:=fun h j=>∫y:Plane,ω h j y • y
      let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
        ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
        ∑l:Fin 4,variance (μ h j l t)
      let tail:=fun h=>16*(τn/(Scales.R L n)^3)*
          (∑j∈Finset.Ico (n+1) (N h+1),‖I h j‖)+
        96*(τn/(Scales.R L n)^4)*
          (∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*B h j)
      let fine:=256*τn*Scales.h L^Scales.beta q*
          HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 t) (bp 1 t)+
        16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
        1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
      let Ψ:=τn*lowerRhs q L κ Λ σObs ε μ G k i t+fine+tail 0+tail 1
      ∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,
        τn*(E (t+h)-E t)/h≤C*((τn/τ)*E t+Ψ)+e)

/-- OUTPUT only: a finite maximum of ACTUAL unweighted lower errors and its coefficients. -/
def GraphMaximumData (q L T κ Λ σObs τStar C:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let b:=fun h j l=>center (μ h j l t)
    let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
    let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
      HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
    let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
    let X:=fun j:Fin n=>Cc j+(∑l:Fin 4,Dy j l)+(∑l:Fin 4,D j l)
    let E:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):NNReal)
    (∀j:Fin n,0≤X j ∧ X j≤E) ∧ 0≤E ∧ (n=0→E=0) ∧
    ∀(k:Fin n)(i:Fin 4),
      Scales.tau q L n*lowerRhs q L κ Λ σObs ε μ G k i t≤
        (22016*Scales.tau q L n*Scales.h L^Scales.beta q+
          (768/σObs^3+67584/σObs^4)*(Scales.tau q L n/Scales.tau q L k))*E ∧
      HierarchyNthSourceGradientClock.positionDifference L k
        (fun l=>μ 0 n l t) (fun l=>μ 1 n l t) (b 0 k i) (b 1 k i)≤2*E ∧
      (ε=ConfigurationField.strength→
        let τ:=Scales.tau q L k
        let τn:=Scales.tau q L n
        let Hk:=min (T/τ) τStar
        let modes:=fun s=>coefficients (weight (κ/4) 1)
          (G k i 0 (s/(Scales.eta q L k)^2)-G k i 1 (s/(Scales.eta q L k)^2))
        let Eki:=fun u=>WienerTerminalDini.terminalNorm κ Λ (κ/2) Hk 1 modes (u/τ)
        let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
        let ω:=fun h j=>ClusterEnergy.vorticity
          (fun l=>Scales.Gamma q L j*ConfigurationField.strength l) (fun l=>μ h j l t)
        let I:=fun h j=>∫y:Plane,ω h j y • y
        let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
          ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
          ∑l:Fin 4,variance (μ h j l t)
        let tail:=fun h=>16*(τn/(Scales.R L n)^3)*
            (∑j∈Finset.Ico (n+1) (N h+1),‖I h j‖)+
          96*(τn/(Scales.R L n)^4)*
            (∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*B h j)
        let ρ:=fun h l=>μ h n l t
        ∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,
          τn*(Eki (t+h)-Eki t)/h≤C*
            ((((1+768/σObs^3+67584/σObs^4)*(τn/τ)+22528*τn*Scales.h L^Scales.beta q)*E+
              16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1))+
              1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)+
              tail 0+tail 1)+e)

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
        CenteredLowerFieldData q L T κ Λ τStar Cproj ε μ n G ∧
        GraphCouplingData q L T κ Λ σObs τStar C N ε μ n G ∧
        GraphMaximumData q L T κ Λ σObs τStar C N ε μ n G :=by
  obtain ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,hChoose⟩:=
    HierarchyMatchedLowerCenteredFieldC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cproj,hCproj,Cp,hCp,Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
      hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  have hGraph:GraphCouplingData q L T κ Λ σObs τStar C N ε μ n G:=by
    dsimp only [GraphCouplingData]
    intro k i
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let Hk:=min (T/τ) τStar
    let modes:=fun s=>coefficients (weight (κ/4) 1)
      (G k i 0 (s/(Scales.eta q L k)^2)-G k i 1 (s/(Scales.eta q L k)^2))
    let D:=WienerTerminalDini.terminalNorm κ Λ (κ/2) Hk 1 modes
    let E:=fun t=>D (t/τ)
    let Vp:=fun h t=>HierarchyVelocitySplitting.nonself q L (N h) k i ε (fun j l=>μ h j l t)
    let Vn:=fun h=>velocity 0 τ d (Vp h)
    let ν:=fun h s=>density d 1 (μ h k i (time 0 τ s))
    let bp:=fun h t=>center (μ h k i t)
    let bn:=fun h s=>MaterialDiskForcingTime.firstMoment (ν h) s
    let Δ:=TranslatedGradientDifference.norm (σObs/4) (Vn 0) (Vn 1) (bn 0) (bn 1)
    let A:=TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0) (Vp 1) (bp 0) (bp 1)
    have hτ:0<τ:=Scales.tau_pos q L k
    have hτn:0<τn:=Scales.tau_pos q L n
    have hHk:0<Hk:=lt_min (div_pos hT hτ) hStar
    have hClock (t:ℝ) (ht:t∈Icc (0:ℝ) (τ*Hk)):t/τ∈Icc (0:ℝ) Hk:=
      ⟨div_nonneg ht.1 hτ.le,(div_le_iff₀ hτ).mpr (by simpa only [mul_comm] using ht.2)⟩
    rcases hDonor k i with ⟨hConclusion,_,_,_,_⟩
    rcases hConclusion with ⟨_,_,hAgreement,hDC,hDini,hIntegral,_⟩
    change ContinuousOn D (Icc 0 Hk) at hDC
    have hEC:ContinuousOn E (Icc 0 (τ*Hk)):=
      hDC.comp (continuousOn_id.div_const τ) hClock
    have hEAgree (t:ℝ) (ht:t∈Icc (0:ℝ) (τ*Hk)):
        E t=wienerNorm (κ/2-Λ*(t/τ)) 1 (modes (t/τ)):=by
      exact hAgreement (t/τ) (hClock t ht)
    have hNonneg:0≤E 0:=by
      dsimp only [E,D,WienerTerminalDini.terminalNorm]
      exact tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    have hZero:E 0=0:=by
      have hh:=hIntegral 0 ⟨le_rfl,hHk.le⟩
      change D 0≤C*(∫s in 0..0,Δ s) at hh
      have hh0:E 0≤0:=by simpa only [E,zero_div,intervalIntegral.integral_same,mul_zero] using hh
      exact le_antisymm hh0 hNonneg
    refine ⟨hEC,hZero,hEAgree,?_⟩
    intro hSigns t ht hClockAll
    have hs:t/τ∈Icc (0:ℝ) Hk:=
      ⟨div_nonneg ht.1 hτ.le,le_min ((div_le_div_iff_of_pos_right hτ).mpr ht.2) (hClockAll k)⟩
    have hRaw:=((hPhysical k i).1 (t/τ) hs).2.2.2.2.2
    change Δ (t/τ)=τ*A (τ*(t/τ)) at hRaw
    rw [mul_div_cancel₀ _ hτ.ne'] at hRaw
    have hFullAt:=(hTail hSigns k i t ht hClockAll).2
    change τn*A t≤_ at hFullAt
    intro e he
    have hν:0<τn/τ:=div_pos hτn hτ
    have hNative:=hDini (t/τ) hs (e/(τn/τ)) (div_pos he hν)
    have hPull:=eventually_nhdsGT_zero_mul_left (inv_pos.mpr hτ) hNative
    filter_upwards [hPull,self_mem_nhdsWithin] with h hh hp
    change 0<h at hp
    have hScaled:=mul_le_mul_of_nonneg_left hh hν.le
    change (τn/τ)*((D (t/τ+τ⁻¹*h)-D (t/τ))/(τ⁻¹*h))≤
      (τn/τ)*(C*(D (t/τ)+Δ (t/τ))+e/(τn/τ)) at hScaled
    have hQuot:τn*(E (t+h)-E t)/h=
        (τn/τ)*((D (t/τ+τ⁻¹*h)-D (t/τ))/(τ⁻¹*h)):=by
      have heq:(t+h)/τ=t/τ+τ⁻¹*h:=by ring
      dsimp only [E]
      rw [heq]
      field_simp
    have hRight:(τn/τ)*(C*(D (t/τ)+Δ (t/τ))+e/(τn/τ))=
        C*((τn/τ)*E t+τn*A t)+e:=by
      rw [hRaw]
      dsimp only [E]
      field_simp
    exact (hQuot.trans_le (hScaled.trans_eq hRight)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hFullAt) (zero_le_one.trans hC)) le_rfl)
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,hIncrement,hMeanOld,hMeanPoint,
    hBall,hShape,hShapeSum,hMeanRemainder,hReduced,hGroup,hWeights,hFull,hTail,hCentered,hGraph,?_⟩
  dsimp only [GraphMaximumData]
  intro t ht hClockAll
  let b:=fun h j l=>center (μ h j l t)
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let X:=fun j:Fin n=>Cc j+(∑l:Fin 4,Dy j l)+(∑l:Fin 4,D j l)
  let E:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):NNReal)
  have hD0 (j:Fin n) (l:Fin 4):0≤D j l:=by
    exact tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
  have hX0 (j:Fin n):0≤X j:=add_nonneg
    (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun l _=>norm_nonneg _)))
    (Finset.sum_nonneg (fun l _=>hD0 j l))
  have hXE (j:Fin n):X j≤E:=by
    have hh:Real.toNNReal (X j)≤(Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (X j)):=
      Finset.le_sup (f:=fun j:Fin n=>Real.toNNReal (X j)) (Finset.mem_univ j)
    have hr:((Real.toNNReal (X j)):ℝ)≤E:=NNReal.coe_le_coe.mpr hh
    simpa only [Real.coe_toNNReal _ (hX0 j)] using hr
  have hE0:0≤E:=NNReal.coe_nonneg _
  have hEmpty:n=0→E=0:=by
    intro hn
    subst n
    simp [E]
  refine ⟨fun j=>⟨hX0 j,hXE j⟩,hE0,hEmpty,?_⟩
  intro k i
  have hCcE (j:Fin n):Cc j≤E:=by
    have hh:=hXE j
    have hY:0≤(∑l:Fin 4,Dy j l):=Finset.sum_nonneg (fun l _=>norm_nonneg _)
    have hD:0≤(∑l:Fin 4,D j l):=Finset.sum_nonneg (fun l _=>hD0 j l)
    dsimp only [X] at hh
    linarith only [hh,hY,hD]
  have hDySum (j:Fin n):(∑l:Fin 4,Dy j l)≤E:=by
    have hh:=hXE j
    have hc0:0≤Cc j:=norm_nonneg _
    have hd0:0≤(∑l:Fin 4,D j l):=Finset.sum_nonneg (fun l _=>hD0 j l)
    dsimp only [X] at hh
    linarith only [hh,hc0,hd0]
  have hDSum (j:Fin n):(∑l:Fin 4,D j l)≤E:=by
    have hh:=hXE j
    have hc0:0≤Cc j:=norm_nonneg _
    have hy0:0≤(∑l:Fin 4,Dy j l):=Finset.sum_nonneg (fun l _=>show 0≤Dy j l from norm_nonneg _)
    dsimp only [X] at hh
    linarith only [hh,hc0,hy0]
  have hDyE (j:Fin n) (l:Fin 4):Dy j l≤E:=
    (Finset.single_le_sum (fun l _=>show 0≤Dy j l from norm_nonneg _) (Finset.mem_univ l)).trans (hDySum j)
  have hDE (j:Fin n) (l:Fin 4):D j l≤E:=
    (Finset.single_le_sum (fun l _=>hD0 j l) (Finset.mem_univ l)).trans (hDSum j)
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let dk:=Scales.d q L k
  let ell:=fun j:Fin n=>if j=k then σObs*dk/2 else max (Scales.R L k) (Scales.R L j)/2
  let P:=fun (j:Fin n) (l:Fin 4)=>‖(b 0 k i-b 0 j l)-(b 1 k i-b 1 j l)‖
  let term:=fun (j:Fin n) (l:Fin 4)=>|Scales.Gamma q L j*ε l| *
    ((16/(ell j)^3)*P j l+(4224*(Scales.a q L j)^2/(ell j)^4)*D j l)
  have hσHi:σObs≤1:=by
    simpa only [hMatched 0 t ht k] using hσhi 0 t ht k (k.isLt.le.trans (hnN 0))
  have hEta (j:Fin n):Scales.eta q L j≤1:=by
    have hh:=hη0.2
    have hj:=hη j
    linarith only [hh,hj,hσHi]
  have hR (j:Fin n):0<Scales.R L j:=Scales.R_pos L j
  have hdR (j:Fin n):Scales.d q L j≤Scales.R L j/8:=by
    have hh:=(div_le_iff₀ (hR j)).mp (Scales.positionRatio_le_one_eighth hq hL j)
    linarith only [hh]
  have haR (j:Fin n):Scales.a q L j≤Scales.R L j/8:=by
    calc
      _≤Scales.d q L j:=by
        simpa only [Scales.a,mul_one] using mul_le_mul_of_nonneg_left (hEta j) (Scales.d_pos q L j).le
      _≤_:=hdR j
  have hSign (j:Fin n) (l:Fin 4):|Scales.Gamma q L j*ε l|=Scales.Gamma q L j:=by
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one]
  have hCross (j:Fin n) (hj:j≠k) (l:Fin 4):
      term j l≤344*(Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j)/2)^2)*E:=by
    let e:=max (Scales.R L k) (Scales.R L j)/2
    have he:0<e:=half_pos ((hR k).trans_le (le_max_left _ _))
    have hRk:Scales.R L k≤2*e:=by dsimp only [e];linarith only [le_max_left (Scales.R L k) (Scales.R L j)]
    have hRj:Scales.R L j≤2*e:=by dsimp only [e];linarith only [le_max_right (Scales.R L k) (Scales.R L j)]
    have hdk:dk≤e/4:=by dsimp only [dk];linarith only [hdR k,hRk]
    have hdj:Scales.d q L j≤e/4:=by linarith only [hdR j,hRj]
    have hPair:=HierarchyAlignedPositions.norm_pair_difference q L b n k j i l
    have hEq:(b 0 k i-b 0 j l)-(b 1 k i-b 1 j l)=
        (b 0 k i-b 1 k i)-(b 0 j l-b 1 j l):=by abel
    have hP:P j l≤5*e*E:=by
      have h1:=mul_le_mul hRk (hCcE k) (norm_nonneg _) (by positivity:0≤2*e)
      have h2:=mul_le_mul hRj (hCcE j) (norm_nonneg _) (by positivity:0≤2*e)
      have h3:=mul_le_mul hdk (hDyE k i) (norm_nonneg _) (by positivity:0≤e/4)
      have h4:=mul_le_mul hdj (hDyE j l) (norm_nonneg _) (by positivity:0≤e/4)
      rw [←hEq] at hPair
      change P j l≤_ at hPair
      dsimp only [Cc,Dy,dk] at h1 h2 h3 h4
      dsimp only [P] at hPair ⊢
      nlinarith only [hPair,h1,h2,h3,h4,mul_nonneg he.le hE0]
    have hPdiv:P j l/e≤5*E:=(div_le_iff₀ he).mpr (by nlinarith only [hP])
    have hafar:Scales.a q L j/e≤1/4:=
      (div_le_iff₀ he).mpr (by linarith only [haR j,hRj])
    have hSquare:(Scales.a q L j/e)^2≤1/16:=by
      have hh:=pow_le_pow_left₀ (div_nonneg (Scales.a_pos q L j).le he.le) hafar 2
      norm_num at hh ⊢
      exact hh
    have hGraph:(Scales.a q L j/e)^2*D j l≤(1/16:ℝ)*E:=
      mul_le_mul hSquare (hDE j l) (hD0 j l) (by norm_num)
    have hTerm:term j l=(Scales.Gamma q L j/e^2)*
        (16*(P j l/e)+4224*((Scales.a q L j/e)^2*D j l)):=by
      dsimp only [term,ell]
      rw [if_neg hj,hSign]
      change Scales.Gamma q L j*((16/e^3)*P j l+(4224*(Scales.a q L j)^2/e^4)*D j l)=_
      field_simp [he.ne']
    rw [hTerm]
    calc
      _≤(Scales.Gamma q L j/e^2)*(16*(5*E)+4224*((1/16:ℝ)*E)):=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hPdiv (by norm_num))
          (mul_le_mul_of_nonneg_left hGraph (by norm_num)))
          (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
      _=344*(Scales.Gamma q L j/e^2)*E:=by ring
  have hSamePair (l:Fin 4):P k l≤dk*(Dy k i+Dy k l):=by
    have he1:(b 0 k i-b 0 k l)-(b 1 k i-b 1 k l)=
        (b 0 k i-b 1 k i)-(b 0 k l-b 1 k l):=by abel
    have he2:(b 0 k i-b 1 k i)-(b 0 k l-b 1 k l)=
        dk • ((HierarchyAlignedPositions.normalizedPosition q L b 0 k i-
          HierarchyAlignedPositions.normalizedPosition q L b 1 k i)-
          (HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
          HierarchyAlignedPositions.normalizedPosition q L b 1 k l)):=by
      rw [HierarchyAlignedPositions.pair_difference q L b n k k i l,
        add_sub_add_left_eq_sub,←smul_sub]
    dsimp only [P]
    rw [he1,he2,norm_smul,Real.norm_of_nonneg (Scales.d_pos q L k).le]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Scales.d_pos q L k).le
  have hSame (l:Fin 4):term k l≤(256/(σObs^3*τ))*E+(67584/(σObs^4*τ))*D k l:=by
    have hdkPos:0<dk:=Scales.d_pos q L k
    have hCoeff:0≤16/(σObs*dk/2)^3:=by positivity
    have hτ:0<τ:=Scales.tau_pos q L k
    have hηSq:(Scales.eta q L k)^2≤1:=by
      simpa only [one_pow] using pow_le_pow_left₀ (Scales.eta_pos q L k).le (hEta k) 2
    calc
      term k l=Scales.Gamma q L k*((16/(σObs*dk/2)^3)*P k l+
          (4224*(Scales.a q L k)^2/(σObs*dk/2)^4)*D k l):=by
        dsimp only [term,ell]
        rw [if_pos rfl,hSign]
      _≤Scales.Gamma q L k*((16/(σObs*dk/2)^3)*(dk*(Dy k i+Dy k l))+
          (4224*(Scales.a q L k)^2/(σObs*dk/2)^4)*D k l):=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hSamePair l) hCoeff) le_rfl) (Scales.Gamma_pos q L k).le
      _=(128/(σObs^3*τ))*(Dy k i+Dy k l)+
          (67584/(σObs^4*τ))*((Scales.eta q L k)^2*D k l):=by
        dsimp only [τ,Scales.tau,Scales.a,dk]
        field_simp [hObs.ne',(Scales.d_pos q L k).ne',(Scales.Gamma_pos q L k).ne']; ring
      _≤(128/(σObs^3*τ))*(2*E)+(67584/(σObs^4*τ))*(1*D k l):=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hDyE k i,hDyE k l]) (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηSq (hD0 k l)) (by positivity))
      _=(256/(σObs^3*τ))*E+(67584/(σObs^4*τ))*D k l:=by ring
  have hSameSum:(∑l∈Finset.univ.erase i,term k l)≤
      ((768/σObs^3+67584/σObs^4)/τ)*E:=by
    have hτ:0<τ:=Scales.tau_pos q L k
    have hdSum:(∑l∈Finset.univ.erase i,D k l)≤E:=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun l _ _=>hD0 k l)).trans (hDSum k)
    calc
      _≤∑l∈Finset.univ.erase i,((256/(σObs^3*τ))*E+(67584/(σObs^4*τ))*D k l):=
        Finset.sum_le_sum (fun l _=>hSame l)
      _=3*((256/(σObs^3*τ))*E)+(67584/(σObs^4*τ))*(∑l∈Finset.univ.erase i,D k l):=by
        rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum]
        simp only [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
          Nat.reduceSub,nsmul_eq_mul,Nat.cast_ofNat]
      _≤3*((256/(σObs^3*τ))*E)+(67584/(σObs^4*τ))*E:=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdSum (by positivity))
      _=((768/σObs^3+67584/σObs^4)/τ)*E:=by field_simp; ring
  let w:=fun j:Fin n=>Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j)/2)^2
  have hCrossSum:(∑j∈Finset.univ.erase k,∑l:Fin 4,term j l)≤
      1376*(∑j∈Finset.univ.erase k,w j)*E:=by
    calc
      _≤∑j∈Finset.univ.erase k,∑l:Fin 4,344*w j*E:=
        Finset.sum_le_sum (fun j hj=>Finset.sum_le_sum
          (fun l _=>hCross j (Finset.mem_erase.mp hj).1 l))
      _=1376*(∑j∈Finset.univ.erase k,w j)*E:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _=>by ring)
  have hMass:τn*(∑j∈Finset.univ.erase k,w j)≤16*τn*Scales.h L^Scales.beta q:=by
    let f:=fun j:ℕ=>Scales.Gamma q L j/((1/2:ℝ)*max (Scales.R L k) (Scales.R L j))^2
    have hEq:(∑j∈Finset.univ.erase k,w j)=∑j∈(Finset.range n).erase k.val,f j:=by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k),
        Finset.sum_erase_eq_sub (Finset.mem_range.mpr k.isLt)]
      have hWhole:(∑j:Fin n,w j)=∑j∈Finset.range n,f j:=by
        rw [←Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl (fun j _=>by dsimp only [w,f];congr 1;ring)
      have hk:w k=f k:=by dsimp only [w,f];congr 1;ring
      rw [hWhole,hk]
    rw [hEq]
    have hh:=HierarchyRelativeCoefficientSums.lower_index_sum hq hL hScale
      (by norm_num:0<(1/2:ℝ)) k.isLt
    norm_num only [one_div,inv_pow,inv_inv,mul_one,show (2:ℝ)^2=4 by norm_num] at hh
    convert hh using 1
  have hCrossTime:τn*(∑j∈Finset.univ.erase k,∑l:Fin 4,term j l)≤
      22016*τn*Scales.h L^Scales.beta q*E:=by
    calc
      _≤τn*(1376*(∑j∈Finset.univ.erase k,w j)*E):=
        mul_le_mul_of_nonneg_left hCrossSum (Scales.tau_pos q L n).le
      _=1376*(τn*(∑j∈Finset.univ.erase k,w j))*E:=by ring
      _≤1376*(16*τn*Scales.h L^Scales.beta q)*E:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by norm_num)) hE0
      _=22016*τn*Scales.h L^Scales.beta q*E:=by ring
  have hSameTime:τn*(∑l∈Finset.univ.erase i,term k l)≤
      (768/σObs^3+67584/σObs^4)*(τn/τ)*E:=by
    exact (mul_le_mul_of_nonneg_left hSameSum (Scales.tau_pos q L n).le).trans_eq (by ring)
  have hLower:τn*lowerRhs q L κ Λ σObs ε μ G k i t≤
      (22016*τn*Scales.h L^Scales.beta q+(768/σObs^3+67584/σObs^4)*(τn/τ))*E:=by
    change τn*((∑j∈Finset.univ.erase k,∑l:Fin 4,term j l)+(∑l∈Finset.univ.erase i,term k l))≤_
    rw [mul_add]
    exact (add_le_add hCrossTime hSameTime).trans_eq (by ring)
  have hP:HierarchyNthSourceGradientClock.positionDifference L k
      (fun l=>μ 0 n l t) (fun l=>μ 1 n l t) (b 0 k i) (b 1 k i)≤2*E:=by
    have hMean (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun l=>μ h n l t)=
        HierarchyAlignedPositions.center b h n:=by
      simp only [HierarchyNthSourceGradientClock.mean,HierarchyAlignedPositions.center,Vortex.SourceRigidResidual.mean,
        Vortex.centroid,Fin.sum_univ_four,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,b]
      exact inv_mul_eq_div _ _
    have hEq:(b 0 k i-HierarchyAlignedPositions.center b 0 n)-
        (b 1 k i-HierarchyAlignedPositions.center b 1 n)=
        Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L b n k+
        dk • (HierarchyAlignedPositions.normalizedPosition q L b 0 k i-
          HierarchyAlignedPositions.normalizedPosition q L b 1 k i):=by
      have hh:=HierarchyAlignedPositions.position_difference q L b n k i
      rw [sub_sub_sub_comm,hh]
      dsimp only [HierarchyAlignedPositions.centerDifference]
      abel
    have hNorm:‖(b 0 k i-HierarchyAlignedPositions.center b 0 n)-
        (b 1 k i-HierarchyAlignedPositions.center b 1 n)‖≤2*E*Scales.R L k:=by
      rw [hEq]
      have hh:=(norm_add_le (Scales.R L k • HierarchyAlignedPositions.alignedCenterDifference L b n k)
        (dk • (HierarchyAlignedPositions.normalizedPosition q L b 0 k i-
          HierarchyAlignedPositions.normalizedPosition q L b 1 k i)))
      dsimp only [dk] at hh ⊢
      simp only [norm_smul,Real.norm_of_nonneg (hR k).le,Real.norm_of_nonneg (Scales.d_pos q L k).le] at hh
      have h1:=mul_le_mul_of_nonneg_left (hCcE k) (hR k).le
      have h2:=mul_le_mul_of_nonneg_left (hDyE k i) (Scales.d_pos q L k).le
      have h3:=mul_le_mul_of_nonneg_right (hdR k) hE0
      dsimp only [Cc,Dy,dk] at h1 h2 h3
      nlinarith only [hh,h1,h2,h3,mul_nonneg (hR k).le hE0]
    dsimp only [HierarchyNthSourceGradientClock.positionDifference]
    rw [hMean 0,hMean 1]
    exact (div_le_iff₀ (hR k)).mpr hNorm
  refine ⟨hLower,hP,?_⟩
  intro hSigns e he
  have hτ:0<τ:=Scales.tau_pos q L k
  have hτn:0<τn:=Scales.tau_pos q L n
  have hEnd:t∈Icc (0:ℝ) (τ*min (T/τ) τStar):=by
    refine ⟨ht.1,?_⟩
    have hh:=le_min ((div_le_div_iff_of_pos_right hτ).mpr ht.2) (hClockAll k)
    simpa only [mul_comm] using (div_le_iff₀ hτ).mp hh
  have hAgree:=((hGraph k i).2.2.1 t hEnd)
  have hGraphLe:=hAgree.trans_le (hDE k i)
  have hSlope:=((hGraph k i).2.2.2 hSigns t ht hClockAll) e he
  have hPscaled:=mul_le_mul_of_nonneg_left hP
    (show 0≤256*τn*Scales.h L^Scales.beta q from
      mul_nonneg (mul_nonneg (by norm_num) hτn.le) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
  have hGscaled:=mul_le_mul_of_nonneg_left hGraphLe (div_pos hτn hτ).le
  filter_upwards [hSlope] with h hh
  apply hh.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  nlinarith only [hLower,hPscaled,hGscaled]

end EulerLean.Patch.HierarchyMatchedLowerGraphCouplingC1
