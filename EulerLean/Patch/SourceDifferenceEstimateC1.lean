/-
Actual C0/C1 source Lemma3.4, frozen PDF26--27/86--88.
The SAME old transparent Conclusion is retained literally. ONE prior
constant choice constructs BOTH actual graphs from ordinary C1 Histories;
no supplied admissibility, modes, ODE, energy or observer result enters.
Static estimates use a closed half-ball inside the spatially smooth
OPEN full ball, with the literal FULL-radius Delta. The final numerical
constant is twice the prior source bound, absorbing the honest192/R
observer factor while preserving the extra eta^4 Delta term. Original
physical functions, time horizon min(T0,tau) and terminal coefficient-only
Dini convention are unchanged. Exact main remains unproved.
-/
import EulerLean.Patch.SourceDifferenceEstimate
import EulerLean.Patch.WienerSourceGraphFactoryC1
import EulerLean.Patch.WienerSourceHistoryComparisonC1
import EulerLean.Patch.WienerSourceHistoryFieldsC1

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open scoped Topology ENNReal
local notation "E"=>Space ℤ

theorem lemma_3_4_c1 {R κ M:ℝ} (hR:0<R) (hκ:0<κ) (hκmax:κ≤1/4) (hM:1≤M):
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τ>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τ≤κ/4 ∧
      ∀{η T₀ ε:ℝ},η∈Ioo (0:ℝ) η₀→0<T₀→ε^2=1→
      ∀{u X Y:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ}
        {V:Fin 2→ℝ→Plane→Plane} {U:Fin 2→Set (ℝ×Plane)} {b₀:Fin 2→Plane},
      (∀i,WienerSourceContractC1.History (T:=T₀) (η:=η) (ε:=ε) (R:=R) (M:=M)
        (u i) (X i) (Y i) (μ i) (μ₀ i) (V i) (U i) (b₀ i))→
      ∃G:Fin 2→ℝ→E,SourceDifferenceEstimate.Conclusion (η:=η) (H:=min T₀ τ)
        (ε:=ε) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) hκ μ V G:=by
  have hM0:0≤M:=zero_le_one.trans hM
  obtain ⟨K,hK,Kloc,hKloc,Λ,hΛ,τ,hτ,η₀,hη₀,hLevel,hηR,hTime,hAbs,hDiff,hSlope,hSmall,hFactory⟩:=
    WienerSourceGraphFactoryC1.exists_parameters hR hκ hκmax hM0
  let J:=K+16*DiskForcingCoefficients.boundConstant*M
  have hJ:0≤J:=by
    have hd:=DiskForcingCoefficients.boundConstant_pos.le
    dsimp only [J]
    positivity
  let Cbase:=WienerSourceComparisonConstants.boundConstant R κ J M τ
  let C:=2*Cbase
  have hMeta:=WienerSourceComparisonConstants.bounds (R:=R) hκ hJ hM0 hτ.le
  have hBase0:0≤Cbase:=zero_le_one.trans hMeta.1
  have hBaseC:Cbase≤C:=by dsimp only [C]; linarith only [hBase0]
  have hOne:1≤C:=hMeta.1.trans hBaseC
  refine ⟨η₀,⟨hη₀,hηR⟩,τ,hτ,Λ,hΛ,C,hOne,J,hJ,hTime,?_⟩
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
  have hComparison:=WienerSourceHistoryComparisonC1.comparison hT₀ hτ hη.1 hs.2.1 hε
    hκ hκmax hΛ.le hTime hR hM0 hJ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.1 hDiff.le
    hHistory hAd G hModes
  obtain ⟨hZero,hΔC,hΔI,hDC,hEndSum,hEq,hClampC,hIncrements,hDini,hGrowth,hClampGrowth⟩:=hComparison
  have hObs0:0≤WienerSourceObserverBound.observerConstant R:=
    zero_le_one.trans (WienerSourceObserverBound.one_le_observerConstant R)
  have h96:96/R≤Cbase:=(le_max_right 1 (96/R)).trans hMeta.2.2.1
  have h96J:(96/R)*J≤Cbase:=
    (mul_le_mul_of_nonneg_right (le_max_right 1 (96/R)) hJ).trans
      ((mul_le_mul_of_nonneg_left (le_max_right 1 J) hObs0).trans hMeta.2.2.2.2.1)
  have h192:192/R≤C:=by
    change 192/R≤2*Cbase
    calc
      192/R=2*(96/R):=by ring
      _≤2*Cbase:=mul_le_mul_of_nonneg_left h96 (by norm_num)
  have h192J:(192/R)*J≤C:=by
    change (192/R)*J≤2*Cbase
    calc
      (192/R)*J=2*((96/R)*J):=by ring
      _≤2*Cbase:=mul_le_mul_of_nonneg_left h96J (by norm_num)
  have hTimeH:Λ*H≤κ/4:=
    (mul_le_mul_of_nonneg_left (min_le_right T₀ τ) hΛ.le).trans hTime
  have hFields:=WienerSourceHistoryFieldsC1.fields hT₀ hH.le (min_le_left T₀ τ) hη.1 hε hκ hΛ.le
    hTimeH hR (by linarith only [hs.1,hR]:η≤R/8) hM hs.2.2.2.2.2 h192 h192J
    hHistory hAd G hModes
  have hDeltaNonneg:∀t∈Icc (0:ℝ) H,0≤TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t:=
    fun _ _=>ENNReal.toReal_nonneg
  have hUniform:=WienerSourceComparisonConstants.uniform_gronwall (R:=R) hκ hJ hM0 hτ.le
    (min_le_right T₀ τ) hΔI hDeltaNonneg hClampGrowth
  refine ⟨G,hE,hFields,?_,hClampC,?_,fun t ht=>((hUniform t ht).2).trans
    (mul_le_mul_of_nonneg_right hBaseC (intervalIntegral.integral_nonneg ht.1
      (fun s hs=>hDeltaNonneg s ⟨hs.1,hs.2.trans ht.2⟩))),?_⟩
  · intro t ht
    simpa only [show κ-Λ*t-κ/2=κ/2-Λ*t by ring] using hEq t ht
  · intro t ht e he
    filter_upwards [hDini t ht e he] with h hh
    apply hh.trans
    have hNorm:0≤WienerTerminalDini.terminalNorm κ Λ (κ/2) H 1
        (fun s=>coefficients (weight (κ/4) 1) (G 0 (s/η^2)-G 1 (s/η^2))) t:=
      tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    exact add_le_add (mul_le_mul_of_nonneg_right (hMeta.2.2.2.1.trans hBaseC)
      (add_nonneg hNorm (hDeltaNonneg t ht))) le_rfl
  · intro i t ht
    have hGraph:=((hE i).2.2.2.2.2.2.2 ⟨t,ht⟩).2.2.2.2.2.2.1
    exact hGraph.trans (mul_le_mul_of_nonneg_right (hMeta.2.1.trans hBaseC) (sq_nonneg η))

end EulerLean.Patch
