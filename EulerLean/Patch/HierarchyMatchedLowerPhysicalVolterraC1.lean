import EulerLean.Patch.HierarchyMatchedLowerGradientBoundC1
import EulerLean.Foundation.TimeScalingFTC

/-!
# Physical Volterra bounds for the SAME selected matched-lower graph family

Source PDF23,26--27,47--48. ONE actual matched-lower producer selects its
finite graph family before any receiver, query time or offset. Every
retained donor Conclusion and receiver estimate is preserved unchanged.
Each donor's OWN normalized discrepancy and graph growth are converted
to its original physical clock using actual all-query norm scaling.

Both original moments, genuine finite derivatives, raw MemLp/finiteness
and raw norm scaling precede real conversion in the existing producer.
Actual physical discrepancy closed continuity and interval integrability
are established BEFORE integral substitution. No second graph family is
chosen or identified, and no age, source time, phase or cutoff is reset.
This is an OUTPUT-retention consumer, not a supplied graph/norm/rate law.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerPhysicalVolterraC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1
open scoped ENNReal Topology

/-- OUTPUT only: actual raw norms and physical growth of THIS donor graph. -/
def PhysicalDonorData (q L T κ Λ R C τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ) (l:Fin 4) (G:Fin 2→ℝ→Space ℤ):Prop :=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let Hcmp:=min (T/τ) τStar
  let Vp:=fun b t=>HierarchyVelocitySplitting.nonself q L (N b) j l ε (fun j l=>μ b j l t)
  let Vn:=fun b=>velocity 0 τ d (Vp b)
  let ν:=fun b s=>density d 1 (μ b j l (time 0 τ s))
  let bp:=fun b t=>center (μ b j l t)
  let bn:=fun b s=>MaterialDiskForcingTime.firstMoment (ν b) s
  let Fp:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (bp 0) (bp 1)
  let Fn:=TranslatedGradientDifference.field (Vn 0) (Vn 1) (bn 0) (bn 1)
  let mp:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (d*R))
  let mn:Measure Plane:=volume.restrict (Metric.ball (0:Plane) R)
  let A:=TranslatedGradientDifference.norm (d*R) (Vp 0) (Vp 1) (bp 0) (bp 1)
  let Δ:=TranslatedGradientDifference.norm R (Vn 0) (Vn 1) (bn 0) (bn 1)
  let D:=fun s=>wienerNorm (κ/2-Λ*s) 1
    (coefficients (weight (κ/4) 1) (G 0 (s/(Scales.eta q L j)^2)-G 1 (s/(Scales.eta q L j)^2)))
  (∀s∈Icc (0:ℝ) Hcmp,MemLp (Fp (τ*s)) ⊤ mp ∧ MemLp (Fn s) ⊤ mn ∧
    eLpNorm (Fp (τ*s)) ⊤ mp<⊤ ∧ eLpNorm (Fn s) ⊤ mn<⊤ ∧
    eLpNorm (Fn s) ⊤ mn=ENNReal.ofReal τ*eLpNorm (Fp (τ*s)) ⊤ mp ∧ Δ s=τ*A (τ*s)) ∧
    ContinuousOn A (Icc 0 (τ*Hcmp)) ∧ IntervalIntegrable A volume 0 (τ*Hcmp) ∧
    (∀t∈Icc (0:ℝ) (τ*Hcmp),(∫s in 0..t/τ,Δ s)=∫u in 0..t,A u) ∧
    ∀t∈Icc (0:ℝ) (τ*Hcmp),D (t/τ)≤C*(∫u in 0..t,A u)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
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
        ∀(k:Fin n)(i:Fin 4),∀t∈Icc (0:ℝ) T,
          (∀j:Fin n,t/Scales.tau q L j≤τStar)→
        ReceiverBound q L κ Λ σObs ε μ G k i t :=by
  dsimp only
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hSelect⟩:=
    HierarchyMatchedLowerGradientBoundC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hReceiver⟩:=hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,?_,hReceiver⟩
  intro j l
  dsimp only [PhysicalDonorData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let Hcmp:=min (T/τ) τStar
  let Vp:=fun b t=>HierarchyVelocitySplitting.nonself q L (N b) j l ε (fun j l=>μ b j l t)
  let Vn:=fun b=>velocity 0 τ d (Vp b)
  let ν:=fun b s=>density d 1 (μ b j l (time 0 τ s))
  let bp:=fun b t=>center (μ b j l t)
  let bn:=fun b s=>MaterialDiskForcingTime.firstMoment (ν b) s
  let Fp:=TranslatedGradientDifference.field (Vp 0) (Vp 1) (bp 0) (bp 1)
  let Fn:=TranslatedGradientDifference.field (Vn 0) (Vn 1) (bn 0) (bn 1)
  let mp:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (d*(σObs/4)))
  let mn:Measure Plane:=volume.restrict (Metric.ball (0:Plane) (σObs/4))
  let A:=TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0) (Vp 1) (bp 0) (bp 1)
  let Δ:=TranslatedGradientDifference.norm (σObs/4) (Vn 0) (Vn 1) (bn 0) (bn 1)
  have hData:=hDonor j l
  rcases hData with ⟨_,hΔC,hΔI,hGrowth,_⟩
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hH:0<Hcmp:=lt_min (div_pos hT hτ) hStar
  have hPhysical:0<τ*Hcmp:=mul_pos hτ hH
  have hjN (b:Fin 2):j.val≤N b:=j.isLt.le.trans (hnN b)
  have hTimeT (s:ℝ) (hs:s∈Icc (0:ℝ) Hcmp):τ*s∈Icc (0:ℝ) T:=by
    refine ⟨mul_nonneg hτ.le hs.1,?_⟩
    calc
      τ*s≤τ*(T/τ):=mul_le_mul_of_nonneg_left (hs.2.trans (min_le_left _ _)) hτ.le
      _=T:=mul_div_cancel₀ _ hτ.ne'
  have hClock (t:ℝ) (ht:t∈Icc (0:ℝ) (τ*Hcmp)):t/τ∈Icc (0:ℝ) Hcmp:=
    ⟨div_nonneg ht.1 hτ.le,(div_le_iff₀ hτ).mpr (by simpa only [mul_comm] using ht.2)⟩
  have hZero:(0:ℝ)∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have hσHi:σObs≤1:=by simpa only [hMatched 0 0 hZero j] using hσhi 0 0 hZero j (hjN 0)
  have hMacroMargin:Scales.h L*σObs/4≤δ:=by
    calc
      _≤Scales.h L/4:=div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hσHi (Scales.h_pos L).le) (by norm_num)
      _≤Scales.h L/2:=div_le_div_of_nonneg_left (Scales.h_pos L).le (by norm_num) (by norm_num)
      _≤δ:=hMargin
  have hrMacro:d*(σObs/4)≤δ*Scales.R L j:=by
    convert NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le hObs.le hMacroMargin j using 1;ring
  have hComp:d*(σObs/4)+σObs*d/32<σObs*d:=by
    calc
      _=(1/4+1/32:ℝ)*(σObs*d):=by ring
      _<1*(σObs*d):=mul_lt_mul_of_pos_right (by norm_num) (mul_pos hObs hd)
      _=σObs*d:=one_mul _
  have hRawQuery (s:ℝ) (hs:s∈Icc (0:ℝ) Hcmp):
      MemLp (Fp (τ*s)) ⊤ mp ∧ MemLp (Fn s) ⊤ mn ∧
      eLpNorm (Fp (τ*s)) ⊤ mp<⊤ ∧ eLpNorm (Fn s) ⊤ mn<⊤ ∧
      eLpNorm (Fn s) ⊤ mn=ENNReal.ofReal τ*eLpNorm (Fp (τ*s)) ⊤ mp ∧ Δ s=τ*A (τ*s):=by
    have htT:=hTimeT s hs
    have htH (b:Fin 2):time 0 τ s∈Icc (0:ℝ) (H b):=by
      simpa only [time,zero_add] using ⟨htT.1,htT.2.trans (hTH b)⟩
    have hCompSep (b:Fin 2):∀v∈Finset.univ.erase l,σObs*d≤
        ‖center (μ b j l (time 0 τ s))-center (μ b j v (time 0 τ s))‖:=by
      simpa only [hMatched b (τ*s) htT j,time,zero_add,centroid,CorrectedEnergyStatic.center] using hsep b (τ*s) htT j (hjN b) l
    have hCompCarrier (b:Fin 2):∀v∈Finset.univ.erase l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (center (μ b j v (time 0 τ s))) (σObs*d/32)→μ b j v (time 0 τ s) y=0:=by
      intro v _
      simpa only [hMatched b (τ*s) htT j,time,zero_add,centroid,CorrectedEnergyStatic.center] using hLocal b (τ*s) htT j (hjN b) v
    have hh:=HierarchyNonselfGradientNormScalingC1.at_time hL hδ hδmax (by positivity:0<σObs/4)
      hrMacro hComp j.isLt N hnN l ε hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass s htH
      (fun b=>TransportedCanonicalReference.reference (H b) (Ω b) (τ*s))
      (fun b k hk v=>by simpa only [time,zero_add] using hcarrier b (τ*s) htT k hk v)
      hCompSep hCompCarrier
    rcases hh with ⟨_,_,_,_,_,hFp,hFn,hFpFin,hFnFin,hRaw,hReal⟩
    change eLpNorm (Fn s) ⊤ mn=ENNReal.ofReal τ*eLpNorm (Fp (time 0 τ s)) ⊤ mp at hRaw
    change Δ s=τ*A (time 0 τ s) at hReal
    exact ⟨by simpa only [time,zero_add] using hFp,hFn,
      by simpa only [time,zero_add] using hFpFin,hFnFin,
      by simpa only [time,zero_add] using hRaw,by simpa only [time,zero_add] using hReal⟩
  have hScaleAt (s:ℝ) (hs:s∈Icc (0:ℝ) Hcmp):Δ s=τ*A (τ*s):=(hRawQuery s hs).2.2.2.2.2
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
  refine ⟨hRawQuery,hAC,hAI,hIntegral,?_⟩
  intro t ht
  have hh:=hGrowth (t/τ) (hClock t ht)
  rw [hIntegral t ht] at hh
  exact hh

end EulerLean.Patch.HierarchyMatchedLowerPhysicalVolterraC1
