import EulerLean.Scales.ReferenceBoxSmall

/-!
# One fixed large L for the concentric receiving-ball margin

Source PDF pp.30--32, the fixed large-L choice behind the concentric
centroid balls in (4.5). The literal h(L)=exp(-L) tends to zero, so the
stronger h(L)*cstar/2 <= delta margin holds eventually. One L is then
chosen above any prior lower bound, with the original log8 and alpha
separation guards. No finite cutoff, derivative order, phase or history
is an input to this choice. The result allows any real cstar, hence in
particular every positive source separation constant.

The compatible producer retains ALL conclusions of the existing
reference-box/scale-margin choice by enlarging its prior threshold.
It neither changes those proofs nor claims the complete stopped-regime,
eta, shooting or global parameter construction.
-/

noncomputable section
namespace EulerLean.Scales.ConcentricMarginParameters
open Filter
open scoped Topology

theorem eventually_margin {delta : ℝ} (hdelta : 0 < delta) (cstar : ℝ) :
    ∀ᶠ L : ℝ in atTop, h L*cstar/2 ≤ delta := by
  have ht : Tendsto (fun L : ℝ => h L*cstar/2) atTop (𝓝 0) := by
    simpa only [h,zero_mul,zero_div] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const cstar).div_const 2
  exact (ht.eventually (gt_mem_nhds hdelta)).mono (fun _ hh => hh.le)

theorem exists_large_L {q delta : ℝ} (hq : 3 ≤ q) (hdelta : 0 < delta)
    (cstar L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧
      h L*cstar/2 ≤ delta := by
  have hh : ∀ᶠ L : ℝ in atTop,
      L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧ h L*cstar/2 ≤ delta := by
    filter_upwards [eventually_ge_atTop L₀,eventually_scale_admissible hq,
      eventually_margin hdelta cstar] with L hLower hScale hMargin
    exact ⟨hLower,hScale.1,hScale.2,hMargin⟩
  exact hh.exists

theorem exists_one_large_L {q B ε delta : ℝ} (hq : 3 ≤ q) (hB : 0 ≤ B)
    (hε : 0 < ε) (hdelta : 0 < delta) (cstar : ℝ) (degrees : Finset ℕ) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧
      h L*cstar/2 ≤ delta ∧ ScaleMarginsAt q L ∧
      (∀ m ∈ degrees, varianceMarginSup q L m < ε) ∧ distanceMarginSup q L < ε ∧
      (∑' n : ℕ, tau q L n*(1+ell q L n)) < ε ∧
      (∀ n : ℕ, B*ReferenceBox.width q L n < 1/16) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_margin hdelta cstar)
  obtain ⟨L,hLower,hL8,hL2,hMargins,hVariance,hDistance,hTime,hBox⟩ :=
    ReferenceBox.exists_one_large_L hq hB hε degrees (max L₀ A)
  exact ⟨L,(le_max_left _ _).trans hLower,hL8,hL2,
    hA L ((le_max_right _ _).trans hLower),hMargins,hVariance,hDistance,hTime,hBox⟩

end EulerLean.Scales.ConcentricMarginParameters
