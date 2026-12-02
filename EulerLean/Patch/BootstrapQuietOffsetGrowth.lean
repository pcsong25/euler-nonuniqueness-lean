import EulerLean.Patch.BootstrapDonorImpulseGrowth
import EulerLean.Patch.BootstrapCoarserCharts
import EulerLean.Patch.BootstrapChartConcentration
import Batteries.Tactic.OpenPrivate

/-! The quiet offset in (5.18) and (5.20) starts at physical time zero.
Its signed impulse grows linearly on the compact chart. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapQuietOffsetGrowth
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedNeutralUpperC1
open scoped Topology

def coefficient : ℝ := impulseConstant/2

theorem coefficient_pos : 0<coefficient := by
  unfold coefficient impulseConstant
  positivity

open private clock_eq from EulerLean.Patch.HierarchyQuietSelectedScaledPhaseC1

private theorem previous_hessian {q L : ℝ} (hq : 3≤q) (hL : 0≤L) (n : ℕ) :
    R L (n-1)^(nu q-3) ≤ R L n^(nu q-3) := by
  simp only [ExteriorHierarchySums.radius_power_eq_exp,Real.exp_le_exp]
  have hn : ((n-1:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hν : nu q-3≤0 := by linarith only [nu_le_fifty_nine_div_twenty_eight hq]
  exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (by positivity) hn 2) (neg_nonpos.mpr hL)) hν

/-- The conversion uses the actual signed first moment of both histories. -/
theorem offset_impulse {q L H t : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (mode : Fin 2) (hn : n≤N) (ht : t∈Icc (0:ℝ) H) :
    ‖offset q L n (canonicalTags h mode) t‖ =
      ‖impulse q L (canonicalTags h mode) n t‖/(2*Gamma q L n*d q L n) := by
  have ht1 : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hv : offset q L n (canonicalTags h mode) t=
      ((d q L n)⁻¹*(1/2:ℝ)) • signedImpulse (centers h mode n t) := by
    change (axes q L n (canonicalTags h mode) t).2=_
    rw [BootstrapChartMaterial.canonical_axes h hg.1 mode n ht1]
    change offset q L n (tags h mode) t=_
    rw [BootstrapChartConcentration.offset_eq_midpoint h hg.1 mode n ht1,
      HierarchySourceMidpointDynamicsC1.midpoint_eq_signed_sum,smul_smul]
    rfl
  rw [hv,(BootstrapDonorImpulse.physical hg mode hn ht).2,norm_smul,norm_smul,
    Real.norm_of_nonneg (by positivity [d_pos q L n]),Real.norm_of_nonneg (Gamma_pos q L n).le]
  field_simp [(Gamma_pos q L n).ne',(d_pos q L n).ne']

theorem on_chart_of_zero {q L H t : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hzero : BootstrapDonorImpulse.InitiallyZero h)
    (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (hArc : C.δarc≤1/128) (hcone : 4≤C.c₀*C.Kout)
    (hL : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L) (hn : n≤N) (ht : t∈Icc (0:ℝ) H) :
    let p:=positionRatio q L n
    ‖offset q L n (canonicalTags h 0) t‖≤p*(coefficient*p^2)*(t/tau q L n) := by
  let τ:=tau q L n
  let dₙ:=d q L n
  let Γ:=Gamma q L n
  have hτ:=tau_pos q L n
  have hd:=d_pos q L n
  have hΓ:=Gamma_pos q L n
  have hb := BootstrapDonorImpulse.on_chart_prefix_of_zero hg hzero hU hδ hArc hcone hL hscale 0 hn ht
    (fun _ _=>Or.inl rfl)
  have hR := previous_hessian hg.1 (L_pos_of_log_eight_le hL).le n
  have hI : 0 ≤ impulseConstant := by unfold impulseConstant;positivity
  have hQ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR
    (mul_nonneg hI (Real.rpow_pos_of_pos (Scales.h_pos L) (beta q)).le))
    (mul_nonneg (mul_nonneg hΓ.le (sq_nonneg dₙ)) ht.1))
  rw [offset_impulse hg 0 hn ht]
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hΓ) hd)).mpr
  refine (hb.trans hQ).trans_eq ?_
  have hc:=clock_eq hg.1 L n
  calc
    _=coefficient*(τ*dₙ*(Scales.h L^beta q*R L n^(nu q-3)))*(t/τ)*(2*Γ*dₙ) := by
      dsimp only [coefficient,τ,dₙ,Γ];field_simp [hτ.ne']
    _=_ := by rw [hc];ring

theorem on_chart {q L H t : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) {P ψ : ℝ} {v : VortexState} (hprep : Prepared h P v ψ)
    (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (hArc : C.δarc≤1/128) (hcone : 4≤C.c₀*C.Kout)
    (hL : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L) (hn : n≤N) (ht : t∈Icc (0:ℝ) H) :
    let p:=positionRatio q L n
    ‖offset q L n (canonicalTags h 0) t‖≤p*(coefficient*p^2)*(t/tau q L n) := by
  exact on_chart_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hprep) hU hδ hArc hcone hL hscale hn ht

end EulerLean.Patch.BootstrapQuietOffsetGrowth
