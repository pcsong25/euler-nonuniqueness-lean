import EulerLean.Patch.HierarchyWienerPhysicalFieldComparisonC1
import EulerLean.Patch.HierarchyNonselfGradientNormScalingC1
import EulerLean.Foundation.TimeScalingFTC

/-!
# Actual hierarchy graph Volterra bound on the original physical clock

Source PDF23,26--27,47--48. ONE actual167 comparison selects BOTH original
histories' graphs. Honest common k<n<=N cutoffs and existing stopped stage
geometry derive all-query252 raw finiteness/normalization. The actual full
nonself discrepancy retains THREE companions and native tau_k.

Actual physical discrepancy C0 and temporal L1 are proved BEFORE changing
the integral variable. The literal source Conclusion is retained on
min(T/tau_k,tauStar); its physical prefix is tau_k times that interval.
There is no age/phase reset, temporal norm certificate, relative envelope,
forcing closure or graph match beyond common indices.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyWienerPhysicalVolterraC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open scoped ENNReal Topology

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    let R:=σObs/4
    let Ctotal:=(512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban:=16/cGap
    let M:=7*Ctotal*Ban
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τStar≤κ/4 ∧
      ∀{H:Fin 2→ℝ}{T q L δ:ℝ}{k n:ℕ}{N:Fin 2→ℕ},
      0<T→(∀b,T≤H b)→3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0≤δ→δ≤1/64→Scales.h L/2≤δ→k<n→(∀b,n≤N b)→Scales.eta q L k<η₀→
      ∀(ε:Fin 4→ℝ),(∀j,|ε j|=1)→∀(i:Fin 4),
      ∀{Ω:Fin 2→ℝ→Plane→ℝ}{Ω₀:Fin 2→Plane→ℝ}
        {X Y:Fin 2→ℝ→Plane→Plane},
      (∀b,Flow.IsInvertibleRegularLagrangianFlowOn (H b) (fun t=>canonicalVelocity (Ω b t)) (X b) (Y b))→
      (∀b,Flow.ExactTransportOn (H b) (Ω b) (Ω₀ b) (X b))→
      (∀b,MemLp (Ω₀ b) 1 volume)→(∀b,MemLp (Ω₀ b) ⊤ volume)→
      ∀(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
        (σ:Fin 2→ℝ→ℕ→ℝ),
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,cGap≤σ b t j)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,σ b t j≤1)→
      (∀b,∀t∈Icc (0:ℝ) T,σ b t k=σObs)→
      (∀b,∀j≤N b,∀l,Flow.ExactTransportOn (H b) (μ b j l) (μ₀ b j l) (X b))→
      (∀b,Ω₀ b=ᵐ[volume] HierarchyVelocitySplitting.density q L (N b) ε (μ₀ b))→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) 1 volume)→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) ⊤ volume)→
      (∀b,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ b j l y)→
      (∀b,∀j≤N b,∀l,(∫y:Plane,μ₀ b j l y)=1)→
      (∀b,∀j≤N b,∀l,HasCompactSupport (μ₀ b j l))→
      (∀b,∀j≤N b,∀l,AEStronglyMeasurable (Function.uncurry (μ b j l))
        (((volume:Measure ℝ).restrict (Icc 0 (H b))).prod (volume:Measure Plane)))→
      (∀b,∀t∈Icc (0:ℝ) T,centroid (μ b k i) t∈Metric.closedBall
        (TransportedCanonicalReference.reference (H b) (Ω b) t+(Scales.R L k:Plane)) (δ*Scales.R L k))→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l:Fin 4,∀v∈Finset.univ.erase l,
        σ b t j*Scales.d q L j≤‖centroid (μ b j l) t-centroid (μ b j v) t‖)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (TransportedCanonicalReference.reference (H b) (Ω b) t+(Scales.R L j:Plane))
          (δ*Scales.R L j)→μ b j l t y=0)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (centroid (μ b j l) t) (σ b t j*Scales.d q L j/32)→μ b j l t y=0)→
      ∀(b₀:Fin 2→Plane),
      (∀b,μ₀ b k i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L k) (b₀ b))→
      let d:=Scales.d q L k
      let τ:=Scales.tau q L k
      let ν:=fun b s=>CanonicalSpatialRescaling.density d 1 (μ b k i (time 0 τ s))
      let Vn:=fun b=>velocity 0 τ d (fun t=>HierarchyVelocitySplitting.nonself q L (N b) k i ε (fun j l=>μ b j l t))
      ∃G:Fin 2→ℝ→WeightedWienerSpace.Space ℤ,
        SourceDifferenceEstimate.Conclusion (η:=Scales.eta q L k) (H:=min (T/τ) τStar)
          (ε:=ε i) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) hκ ν Vn G ∧
        let Hcmp:=min (T/τ) τStar
        let Vp:=fun b t=>HierarchyVelocitySplitting.nonself q L (N b) k i ε (fun j l=>μ b j l t)
        let bp:=fun b t=>center (μ b k i t)
        let A:=TranslatedGradientDifference.norm (d*R) (Vp 0) (Vp 1) (bp 0) (bp 1)
        let Δ:=TranslatedGradientDifference.norm R (Vn 0) (Vn 1)
          (MaterialDiskForcingTime.firstMoment (ν 0)) (MaterialDiskForcingTime.firstMoment (ν 1))
        let D:=fun s=>wienerNorm (κ/2-Λ*s) 1
          (coefficients (weight (κ/4) 1) (G 0 (s/(Scales.eta q L k)^2)-G 1 (s/(Scales.eta q L k)^2)))
        ContinuousOn Δ (Icc 0 Hcmp) ∧ IntervalIntegrable Δ volume 0 Hcmp ∧
        ContinuousOn A (Icc 0 (τ*Hcmp)) ∧ IntervalIntegrable A volume 0 (τ*Hcmp) ∧
        (∀s∈Icc (0:ℝ) Hcmp,Δ s=τ*A (τ*s)) ∧
        (∀t∈Icc (0:ℝ) (τ*Hcmp),(∫s in 0..t/τ,Δ s)=∫u in 0..t,A u) ∧
        ∀t∈Icc (0:ℝ) (τ*Hcmp),D (t/τ)≤C*(∫u in 0..t,A u) :=by
  dsimp only
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hCompare⟩:=
    HierarchyWienerPhysicalFieldComparisonC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ k n N hT hTH hq hL hScale hδ hδmax hMargin hkn hnN hη ε hε i
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hObserved htr hInit h1 hTop hpos hmass hCS hμ
    hlocal hsep hcarrier hLocal b0 hDisk
  have hkN (b:Fin 2):k≤N b:=(Nat.le_of_lt hkn).trans (hnN b)
  obtain ⟨G,hConclusion,hΔC,hΔI,hGrowth,_⟩:=hCompare hT hTH hq hL hScale hδ hδmax
    hMargin hkN hη ε hε i hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hObserved htr hInit
    h1 hTop hpos hmass hCS hμ hlocal hsep hcarrier hLocal b0 hDisk
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let Hcmp:=min (T/τ) τStar
  let Vp:=fun b t=>HierarchyVelocitySplitting.nonself q L (N b) k i ε (fun j l=>μ b j l t)
  let Vn:=fun b=>velocity 0 τ d (Vp b)
  let ν:=fun b s=>density d 1 (μ b k i (time 0 τ s))
  let bp:=fun b t=>center (μ b k i t)
  let A:=TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0) (Vp 1) (bp 0) (bp 1)
  let Δ:=TranslatedGradientDifference.norm (σObs/4) (Vn 0) (Vn 1)
    (MaterialDiskForcingTime.firstMoment (ν 0)) (MaterialDiskForcingTime.firstMoment (ν 1))
  have hd:0<d:=Scales.d_pos q L k
  have hτ:0<τ:=Scales.tau_pos q L k
  have hH:0<Hcmp:=lt_min (div_pos hT hτ) hStar
  have hPhysical:0<τ*Hcmp:=mul_pos hτ hH
  have hTimeT (s:ℝ) (hs:s∈Icc (0:ℝ) Hcmp):τ*s∈Icc (0:ℝ) T:=by
    refine ⟨mul_nonneg hτ.le hs.1,?_⟩
    calc
      τ*s≤τ*(T/τ):=mul_le_mul_of_nonneg_left (hs.2.trans (min_le_left _ _)) hτ.le
      _=T:=mul_div_cancel₀ _ hτ.ne'
  have hClock (t:ℝ) (ht:t∈Icc (0:ℝ) (τ*Hcmp)):t/τ∈Icc (0:ℝ) Hcmp:=
    ⟨div_nonneg ht.1 hτ.le,(div_le_iff₀ hτ).mpr (by simpa only [mul_comm] using ht.2)⟩
  have hZero:(0:ℝ)∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have hσHi:σObs≤1:=by simpa only [hObserved 0 0 hZero] using hσhi 0 0 hZero k (hkN 0)
  have hMacroMargin:Scales.h L*σObs/4≤δ:=by
    calc
      _≤Scales.h L/4:=div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hσHi (Scales.h_pos L).le) (by norm_num)
      _≤Scales.h L/2:=div_le_div_of_nonneg_left (Scales.h_pos L).le (by norm_num) (by norm_num)
      _≤δ:=hMargin
  have hrMacro:d*(σObs/4)≤δ*Scales.R L k:=by
    convert NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le hObs.le hMacroMargin k using 1;ring
  have hComp:d*(σObs/4)+σObs*d/32<σObs*d:=by
    calc
      _=(1/4+1/32:ℝ)*(σObs*d):=by ring
      _<1*(σObs*d):=mul_lt_mul_of_pos_right (by norm_num) (mul_pos hObs hd)
      _=σObs*d:=one_mul _
  have hScaleAt (s:ℝ) (hs:s∈Icc (0:ℝ) Hcmp):Δ s=τ*A (τ*s):=by
    have htT:=hTimeT s hs
    have htH (b:Fin 2):time 0 τ s∈Icc (0:ℝ) (H b):=by
      simpa only [time,zero_add] using ⟨htT.1,htT.2.trans (hTH b)⟩
    have hCompSep (b:Fin 2):∀l∈Finset.univ.erase i,σObs*d≤
        ‖center (μ b k i (time 0 τ s))-center (μ b k l (time 0 τ s))‖:=by
      simpa only [hObserved b (τ*s) htT,time,zero_add,centroid,CorrectedEnergyStatic.center] using hsep b (τ*s) htT k (hkN b) i
    have hCompCarrier (b:Fin 2):∀l∈Finset.univ.erase i,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (center (μ b k l (time 0 τ s))) (σObs*d/32)→μ b k l (time 0 τ s) y=0:=by
      intro l _
      simpa only [hObserved b (τ*s) htT,time,zero_add,centroid,CorrectedEnergyStatic.center] using hLocal b (τ*s) htT k (hkN b) l
    have hh:=HierarchyNonselfGradientNormScalingC1.at_time hL hδ hδmax (by positivity:0<σObs/4)
      hrMacro hComp hkn N hnN i ε hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass s htH
      (fun b=>TransportedCanonicalReference.reference (H b) (Ω b) (τ*s))
      (fun b j hj l=>by simpa only [time,zero_add] using hcarrier b (τ*s) htT j hj l)
      hCompSep hCompCarrier
    have hEq:=hh.2.2.2.2.2.2.2.2.2.2
    change Δ s=τ*A (time 0 τ s) at hEq
    simpa only [time,zero_add] using hEq
  have hPhysicalEq (t:ℝ) (ht:t∈Icc (0:ℝ) (τ*Hcmp)):A t=τ⁻¹*Δ (t/τ):=by
    have hh:=hScaleAt (t/τ) (hClock t ht)
    rw [mul_div_cancel₀ _ hτ.ne'] at hh
    rw [hh,←mul_assoc,inv_mul_cancel₀ hτ.ne',one_mul]
  have hAC:ContinuousOn A (Icc 0 (τ*Hcmp)):=by
    have hCompC:ContinuousOn (fun t:ℝ=>Δ (t/τ)) (Icc 0 (τ*Hcmp)):=
      hΔC.comp (continuousOn_id.div_const τ) hClock
    exact (hCompC.const_smul τ⁻¹).congr (fun t ht=>hPhysicalEq t ht)
  have hAI:IntervalIntegrable A volume 0 (τ*Hcmp):=hAC.intervalIntegrable_of_Icc hPhysical.le
  have hIntegral (t:ℝ) (ht:t∈Icc (0:ℝ) (τ*Hcmp)):
      (∫s in 0..t/τ,Δ s)=∫u in 0..t,A u:=by
    calc
      _=∫s in 0..t/τ,τ*A (τ*s):=by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs':s∈Icc (0:ℝ) (t/τ):=by simpa only [uIcc_of_le (hClock t ht).1] using hs
        exact hScaleAt s ⟨hs'.1,hs'.2.trans (hClock t ht).2⟩
      _=∫u in 0..t,A u:=TimeScalingFTC.integral_original hτ (fun _=>rfl) t
  refine ⟨G,hConclusion,hΔC,hΔI,hAC,hAI,hScaleAt,hIntegral,?_⟩
  intro t ht
  have hh:=hGrowth (t/τ) (hClock t ht)
  rw [hIntegral t ht] at hh
  exact hh

end EulerLean.Patch.HierarchyWienerPhysicalVolterraC1
