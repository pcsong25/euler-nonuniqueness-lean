import EulerLean.Patch.BootstrapQuietOffsetGrowth
import EulerLean.Patch.BootstrapNativeParameterJets
import EulerLean.Vortex.SourceScaledQuadraticPhaseDifference
import EulerLean.Vortex.SourceQuadraticShapeDifference

/-! Quadratic internal terms of (5.20) and (5.21). Keeping the quiet
offset's original age produces the factor B times age before taking norms. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapQuadraticComparison
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedScaledPhaseC1
open SourceQuadraticOffsetDifference BootstrapQuietOffsetGrowth
open scoped Topology
open private numerical_bounds from EulerLean.Patch.HierarchyQuietSelectedScaledPhaseC1

def Terms {q L : ℝ} {N : ℕ} {hq : 1<q} (h : Pair q L N hq) (Cs Cp : ℝ)
    (j : ℕ) (φ : Fin 2→ℝ→ℝ) (t : ℝ) : Prop :=
  let x := positionRatio q L j
  let τ := tau q L j
  let age := t/τ
  let b := coefficient*x^2
  let a := coefficient*(τ*Scales.h L^beta q)
  let P := fun mode=>actualParameters q L (canonicalTags h mode) j (φ mode) t
  let ξ := x⁻¹ • ((P 1).2.2-(P 0).2.2)
  let cost := x^2*(b*age*‖ξ‖+‖ξ‖^2)+a*age*‖shapeCoordinates (P 1)-shapeCoordinates (P 0)‖
  (P 1).2.2-(P 0).2.2=x • ξ ∧ ‖(P 0).2.2‖≤x*b*age ∧ 0≤age ∧ 0≤b ∧ b≤a ∧ x^2*b*age≤1 ∧
    ‖SourceQuadraticShapeDifference.coordinateError (P 1)-SourceQuadraticShapeDifference.coordinateError (P 0)‖≤Cs*cost ∧
    |SourceQuadraticPhaseDifference.phaseError (P 1)-SourceQuadraticPhaseDifference.phaseError (P 0)|≤Cp*cost

theorem eventually_all_of_zero {q : ℝ} (h3 : 3≤q) :
    ∃Cs>0,∃Cp>0,∀ᶠ L:ℝ in atTop,∀{N n : ℕ} {hq : 1<q} {h : Pair q L N hq} {H T : ℝ}
      {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      ∀{Φ : Phases n},PhaseData h n Φ T →
      (∀j:Fin (n+1),∀t∈Icc (0:ℝ) T,Terms h Cs Cp j (Φ j) t) ∧
        ∀j:Fin (n+1),ScaledQueryData q L 0 (T/tau q L j) Cp coefficient j (canonicalTags h) (Φ j) := by
  obtain ⟨Cs,hCs,hsbound⟩:=SourceQuadraticShapeDifference.exists_scaled_bound
  obtain ⟨Cp,hCp,hpbound⟩:=SourceScaledQuadraticPhaseDifference.exists_bound
  refine ⟨Cs,hCs,Cp,hCp,?_⟩
  filter_upwards [eventually_scale_admissible h3,eventually_ge_atTop (Real.log coefficient/(beta q+2))] with L hl hnum
  intro N n hq h H T C B r hg hzero hU hδ hArc hcone hT hc Φ hΦ
  have hn:=((hc.resolve_left (by decide)).1).le
  obtain ⟨hrows,_,_⟩:=BootstrapNativeParameterJets.on_chart hg hl.1 hl.2 hU hδ hT hc hΦ
  have hr (j:Fin (n+1)) (t:ℝ) (ht:t∈Icc (0:ℝ) T) : Terms h Cs Cp j (Φ j) t := by
    let x:=positionRatio q L j
    let τ:=tau q L j
    let b:=coefficient*x^2
    let a:=coefficient*(τ*Scales.h L^beta q)
    let age:=t/τ
    let p:=fun mode=>actualParameters q L (canonicalTags h mode) j (Φ j mode) t
    let ξ:=x⁻¹ • ((p 1).2.2-(p 0).2.2)
    have htH : t∈Icc (0:ℝ) H := ⟨ht.1,ht.2.trans hT.2⟩
    have hjN : (j:ℕ)≤N := (Nat.le_of_lt_succ j.isLt).trans hn
    have hx:0<x:=positionRatio_pos q L j
    have hd : (p 1).2.2-(p 0).2.2=x • ξ := by rw [smul_smul,mul_inv_cancel₀ hx.ne',one_smul]
    have hq0 : ‖(p 0).2.2‖≤x*b*age := on_chart_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2 hjN htH
    have hage : 0≤age := div_nonneg ht.1 (tau_pos q L j).le
    obtain ⟨hb,hba,hsmall⟩:=numerical_bounds h3 (L_pos_of_log_eight_le hl.1).le coefficient_pos hnum
      j t ⟨ht.1,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
    have hp (m:Fin 2):=(hrows j t ht m).2
    exact ⟨hd,hq0,hage,hb,hba,hsmall,
      hsbound (p 1) (p 0) x b age a _ ξ (hp 1).1 (hp 0).1 (hp 1).2.1 (hp 0).2.1
        hx.le hb hage hba hd hq0 hsmall le_rfl,
      hpbound (p 1) (p 0) x b age a _ ξ (hp 1).1 (hp 0).1 (hp 1).2.1 (hp 0).2.1
        hx.le hb hage hba hd hq0 hsmall le_rfl⟩
  refine ⟨hr,?_⟩
  intro j s hs
  let τ:=tau q L j
  have hτ:0<τ:=tau_pos q L j
  have hs' : s∈Icc (0:ℝ) (T/τ) := by simpa only [zero_div,neg_zero] using hs
  have ht : time 0 τ s∈Icc (0:ℝ) T := by
    refine ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs'.1),?_⟩
    simpa only [time,zero_add,mul_div_cancel₀ _ hτ.ne'] using
      (mul_le_mul_of_nonneg_left hs'.2 hτ.le)
  have hh:=hr j _ ht
  have hclock : time 0 τ s/τ=s := by unfold time;rw [zero_add,mul_div_cancel_left₀ s hτ.ne']
  dsimp only [Terms] at hh
  rw [show time 0 τ s/tau q L j=s from hclock] at hh
  obtain ⟨he,hq0,hage,hb,hba,hsmall,_,hphase⟩:=hh
  simp only [zero_div,zero_add]
  exact ⟨he,hq0,hage,hb,hba,hsmall,hphase⟩

theorem eventually_all {q : ℝ} (h3 : 3≤q) :
    ∃Cs>0,∃Cp>0,∀ᶠ L:ℝ in atTop,∀{N n : ℕ} {hq : 1<q} {h : Pair q L N hq} {H T : ℝ}
      {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference},
      Regime C B r h H → ∀{P ψ : ℝ} {v : VortexState},Prepared h P v ψ →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      T∈Icc (0:ℝ) H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      ∀{Φ : Phases n},PhaseData h n Φ T →
      (∀j:Fin (n+1),∀t∈Icc (0:ℝ) T,Terms h Cs Cp j (Φ j) t) ∧
        ∀j:Fin (n+1),ScaledQueryData q L 0 (T/tau q L j) Cp coefficient j (canonicalTags h) (Φ j) := by
  obtain ⟨Cs,hCs,Cp,hCp,hall⟩:=eventually_all_of_zero h3
  refine ⟨Cs,hCs,Cp,hCp,?_⟩
  filter_upwards [hall] with L useAt
  intro N n hq h H T C B r hg P ψ v hp
  exact useAt hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapQuadraticComparison
