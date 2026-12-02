/-
Source Lemma3.4, frozen PDF26--27 and Section7.3 PDF81--89.
ONE prior choice of constants constructs BOTH actual original histories'
graphs through exactly min(T0,tau), before every scale, sign and cutoff.
The true absolute estimate uses nonzero circular frequencies and the
proved forcing correction; actual compact-prefix continuation retains
the initial corrected budget. The original graph equations then give
the proportional comparison, and actual mass/centroid cancellations give
ALL physical self-field derivatives and the finer eta^4 observer term.
History and Conclusion are transparent literal source propositions;
no analytic profile, PDE law or comparison estimate is an input.
The main nonuniqueness theorem remains a separate unproved obligation.
-/
import EulerLean.Patch.WienerSourceGraphFactory
import EulerLean.Patch.WienerSourceHistoryComparison
import EulerLean.Patch.WienerSourceHistoryFields
import EulerLean.Patch.WienerSourceComparisonConstants

noncomputable section
namespace EulerLean.Patch.SourceDifferenceEstimate
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open scoped Topology ENNReal
local notation "E"=>Space ℤ

/-- The actual source graphs and all estimates (3.14)--(3.19). The graph
coefficients extend constantly after the terminal time only to state the
right-Dini estimate there; every actual physical value is preserved. -/
def Conclusion {η H ε κ Λ J R M C:ℝ} (hκ:0<κ)
    (μ:Fin 2→ℝ→Plane→ℝ) (V:Fin 2→ℝ→Plane→Plane) (G:Fin 2→ℝ→E):Prop:=
  let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
    (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
  let F:=fun t=>coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2))
  let D:=WienerTerminalDini.terminalNorm κ Λ (κ/2) H 1 F
  (∀i,WienerSourceContract.Evolution (η:=η) (H:=H) (ε:=ε) (Λ:=Λ) (J:=J) hκ (μ i) (V i) (G i)) ∧
    WienerSourceHistoryFields.Properties (η:=η) (H:=H) (ε:=ε) (κ:=κ) (Λ:=Λ)
      (R:=R) (M:=M) (C:=C) μ V G ∧
    (∀t∈Icc (0:ℝ) H,D t=wienerNorm (κ/2-Λ*t) 1 (F t)) ∧
    ContinuousOn D (Icc 0 H) ∧
    (∀t∈Icc (0:ℝ) H,∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,(D (t+h)-D t)/h≤C*(D t+Δ t)+e) ∧
    (∀t∈Icc (0:ℝ) H,D t≤C*(∫s in 0..t,Δ s)) ∧
    ∀i,∀t∈Icc (0:ℝ) H,
      wienerNorm (κ-Λ*t) 1 (coefficients (weight (κ/4) 1) (G i (t/η^2)))+
        wienerNorm (κ/2-Λ*t) 2 (coefficients (weight (κ/4) 1) (G i (t/η^2)))≤C*η^2

end EulerLean.Patch.SourceDifferenceEstimate

namespace EulerLean.Patch
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open scoped Topology ENNReal
local notation "E"=>Space ℤ

theorem lemma_3_4 {R κ M:ℝ} (hR:0<R) (hκ:0<κ) (hκmax:κ≤1/4) (hM:1≤M):
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τ>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τ≤κ/4 ∧
      ∀{η T₀ ε:ℝ},η∈Ioo (0:ℝ) η₀→0<T₀→ε^2=1→
      ∀{u X Y:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ}
        {V:Fin 2→ℝ→Plane→Plane} {U:Fin 2→Set (ℝ×Plane)} {b₀:Fin 2→Plane},
      (∀i,WienerSourceContract.History (T:=T₀) (η:=η) (ε:=ε) (R:=R) (M:=M)
        (u i) (X i) (Y i) (μ i) (μ₀ i) (V i) (U i) (b₀ i))→
      ∃G:Fin 2→ℝ→E,SourceDifferenceEstimate.Conclusion (η:=η) (H:=min T₀ τ)
        (ε:=ε) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) hκ μ V G:=by
  have hM0:0≤M:=zero_le_one.trans hM
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,hFactory⟩:=
    WienerSourceGraphFactory.exists_parameters hR hκ hκmax hM0
  let J:=K+16*DiskForcingCoefficients.boundConstant*M
  have hJ:0≤J:=by
    have hd:=DiskForcingCoefficients.boundConstant_pos.le
    dsimp only [J]
    positivity
  let C:=WienerSourceComparisonConstants.boundConstant R κ J M τ
  have hMeta:=WienerSourceComparisonConstants.bounds (R:=R) hκ hJ hM0 hτ.le
  refine ⟨η₀,⟨hη₀,hηR⟩,τ,hτ,Λ,hΛ,C,hMeta.1,J,hJ,hTime,?_⟩
  intro η T₀ ε hη hT₀ hε u X Y μ μ₀ V U b₀ hHistory
  have hηc:η∈Ioc (0:ℝ) η₀:=⟨hη.1,hη.2.le⟩
  obtain ⟨G,hE,hAd⟩:=hFactory hηc hT₀ hε hHistory
  let H:=min T₀ τ
  have hH:0<H:=lt_min hT₀ hτ
  have hs:=hSmall η hηc
  have hModes:∀i,∀s∈Icc (0:ℝ) (H/η^2),coefficients (weight (κ/4) 1) (G i s)=
      WienerIntrinsicProfile.modes η (μ i (η^2*s)):=by
    intro i s ht
    exact ((hE i).2.2.2.2.1 s ht).2.2.2.2.1
  have hComparison:=WienerSourceHistoryComparison.comparison hT₀ hτ hη.1 hs.2.1 hε
    hκ hκmax hΛ.le hTime hR hM0 hJ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.1 hDiff.le
    hHistory hAd G hModes
  obtain ⟨hZero,hΔC,hΔI,hDC,hEndSum,hEq,hClampC,hIncrements,hDini,hGrowth,hClampGrowth⟩:=hComparison
  have hObs0:0≤WienerSourceObserverBound.observerConstant R:=
    zero_le_one.trans (WienerSourceObserverBound.one_le_observerConstant R)
  have h96:96/R≤C:=(le_max_right 1 (96/R)).trans hMeta.2.2.1
  have h96J:(96/R)*J≤C:=
    (mul_le_mul_of_nonneg_right (le_max_right 1 (96/R)) hJ).trans
      ((mul_le_mul_of_nonneg_left (le_max_right 1 J) hObs0).trans hMeta.2.2.2.2.1)
  have hTimeH:Λ*H≤κ/4:=
    (mul_le_mul_of_nonneg_left (min_le_right T₀ τ) hΛ.le).trans hTime
  have hFields:=WienerSourceHistoryFields.fields hT₀ hH.le (min_le_left T₀ τ) hη.1 hε hκ hΛ.le
    hTimeH hR (by linarith only [hs.1,hR]:η≤R/4) hM hs.2.2.2.2.2 h96 h96J
    hHistory hAd G hModes
  have hDeltaNonneg:∀t∈Icc (0:ℝ) H,0≤TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t:=
    fun _ _=>ENNReal.toReal_nonneg
  have hUniform:=WienerSourceComparisonConstants.uniform_gronwall (R:=R) hκ hJ hM0 hτ.le
    (min_le_right T₀ τ) hΔI hDeltaNonneg hClampGrowth
  refine ⟨G,hE,hFields,?_,hClampC,?_,fun t ht=>(hUniform t ht).2,?_⟩
  · intro t ht
    simpa only [show κ-Λ*t-κ/2=κ/2-Λ*t by ring] using hEq t ht
  · intro t ht e he
    filter_upwards [hDini t ht e he] with h hh
    apply hh.trans
    have hNorm:0≤WienerTerminalDini.terminalNorm κ Λ (κ/2) H 1
        (fun s=>coefficients (weight (κ/4) 1) (G 0 (s/η^2)-G 1 (s/η^2))) t:=
      tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    exact add_le_add (mul_le_mul_of_nonneg_right hMeta.2.2.2.1
      (add_nonneg hNorm (hDeltaNonneg t ht))) le_rfl
  · intro i t ht
    have hGraph:=((hE i).2.2.2.2.2.2.2 ⟨t,ht⟩).2.2.2.2.2.2.1
    exact hGraph.trans (mul_le_mul_of_nonneg_right hMeta.2.1 (sq_nonneg η))

end EulerLean.Patch
