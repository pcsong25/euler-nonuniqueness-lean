import EulerLean.Patch.HierarchyWienerSourceHistoryC1
import EulerLean.Patch.SourceDifferenceEstimateC1

/-!
# Actual two-history hierarchy application of source Lemma3.4

Source PDF26--27 and41--52. Fixed positive cGap, observed stage allowance
sigmaObs and source strip parameter precede every scale, index, cutoff
and history. BOTH original canonical total/tag transports supply their
own actual single-tag C1 Histories internally. Their physical prefixes
may sit in different larger original histories and have different finite
cutoffs. The observed original disk radius, sign and source clock agree;
the initial disk centers may differ, as allowed by Lemma3.4.

The literal existing SourceDifferenceEstimate.Conclusion is the output,
on min(T/tau_k,tauStar). The true full nonself field retains the THREE
same-index companions. No incoming History, graph, mode, regularity,
norm, field split, phase or proportional-comparison certificate is input.
There is no disk/age reset. Geometry remains an honest common-prefix
bootstrap input, and the relative hierarchy forcing is still to be proved.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyWienerComparisonC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem source_norm_one_le {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    1≤7*((512/c^2)+(33554432/c^4)+(1179648/c^4)*(16/c)^2)*(16/c) :=by
  have hc2:0<c^2:=sq_pos_of_pos hc
  have hc21:c^2≤1:=pow_le_one₀ hc.le hc1
  have hFirst:1≤512/c^2:=(le_div_iff₀ hc2).mpr (by
    simpa only [one_mul] using hc21.trans (by norm_num : (1:ℝ)≤512))
  have hBan:1≤16/c:=(le_div_iff₀ hc).mpr (by
    simpa only [one_mul] using hc1.trans (by norm_num : (1:ℝ)≤16))
  have hC:1≤(512/c^2)+(33554432/c^4)+(1179648/c^4)*(16/c)^2:=by
    have hSecond:0≤33554432/c^4:=by positivity
    have hThird:0≤(1179648/c^4)*(16/c)^2:=by positivity
    exact (hFirst.trans (le_add_of_nonneg_right hSecond)).trans (le_add_of_nonneg_right hThird)
  have hSeven:1≤7*((512/c^2)+(33554432/c^4)+(1179648/c^4)*(16/c)^2):=
    one_le_mul_of_one_le_of_one_le (by norm_num) hC
  exact one_le_mul_of_one_le_of_one_le hSeven hBan

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    let R:=σObs/4
    let Ctotal:=(512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban:=16/cGap
    let M:=7*Ctotal*Ban
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τStar≤κ/4 ∧
      ∀{H:Fin 2→ℝ}{T q L δ:ℝ}{k:ℕ}{N:Fin 2→ℕ},
      0<T→(∀b,T≤H b)→3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0≤δ→δ≤1/64→Scales.h L/2≤δ→(∀b,k≤N b)→Scales.eta q L k<η₀→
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
          (ε:=ε i) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) hκ ν Vn G :=by
  dsimp only
  have hR:0<σObs/4:=div_pos hObs (by norm_num)
  have hM:=source_norm_one_le hc hc1
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hCompare⟩:=lemma_3_4_c1 hR hκ hκmax hM
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ k N hT hTH hq hL hScale hδ hδmax hMargin hkN hη ε hε i
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hObserved htr hInit h1 hTop hpos hmass hCS hμ
    hlocal hsep hcarrier hLocal b0 hDisk
  have hHistory (b:Fin 2):=HierarchyWienerSourceHistoryC1.history hT (hTH b) hq hL hScale
    hδ hδmax hc hMargin σObs (hkN b) ε hε i (hflow b) (hΩtr b) (hΩ1 b) (hΩTop b)
    (μ b) (μ0 b) (σ b) (hσ b) (hσhi b) (hObserved b) (htr b) (hInit b)
    (h1 b) (hTop b) (hpos b) (hmass b) (hCS b) (hμ b) (hlocal b) (hsep b) (hcarrier b) (hLocal b)
    (b0 b) (hDisk b)
  have hεsq:(ε i)^2=1:=by rw [←sq_abs,hε i];norm_num
  exact hCompare ⟨Scales.eta_pos q L k,hη⟩ (div_pos hT (Scales.tau_pos q L k)) hεsq hHistory

end EulerLean.Patch.HierarchyWienerComparisonC1
