import EulerLean.Patch.NormalizedSourceReceiverGeometry

/-!
# One original large L for outgoing remote confinement and receivers

Source PDF34,40--42. The existing complete one-L receiver/margin choice
is invoked ONCE above a fixed scalar threshold. ALL previous scale,
variance, distance, summable-time and reference-box margins are retained.
The stronger136*h^beta<delta needed for genuine c_ext confinement holds
for this SAME L, before ANY index, cutoff, flow, query time or phase.
No previous selected physical history or source density is changed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingRemoteParameters
open Filter
open scoped Topology

theorem exists_one_large_L {q B ε δ r:ℝ} (hq:3≤q) (hB:0≤B)
    (hε:0<ε) (hδ:0<δ) (hr:0≤r) (degrees:Finset ℕ) (L₀:ℝ) :
    ∃L:ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧
      136*Scales.h L^Scales.beta q<δ ∧
      (∀n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀m∈degrees,Scales.varianceMarginSup q L m<ε) ∧ Scales.distanceMarginSup q L<ε ∧
      (∑'n:ℕ,Scales.tau q L n*(1+Scales.ell q L n))<ε ∧
      (∀n:ℕ,B*Scales.ReferenceBox.width q L n<1/16) := by
  obtain ⟨A,hA⟩:=eventually_atTop.mp
    (Scales.ConcentricMarginParameters.eventually_margin (half_pos hδ) (272:ℝ))
  obtain ⟨L,hLower,hL8,hL2,hCore,hMargins,hVariance,hDistance,hTime,hBox⟩:=
    NormalizedSourceReceiverGeometry.exists_one_large_L hq hB hε hδ hr degrees (max L₀ A)
  have hAdmissible:0≤L:=(Scales.L_pos_of_log_eight_le hL8).le
  have hh:Scales.h L≤1:=by
    rw [Scales.h,Real.exp_le_one_iff]
    exact neg_nonpos.mpr hAdmissible
  have hPower:Scales.h L^Scales.beta q≤Scales.h L:=
    Real.rpow_le_self_of_le_one (Scales.h_pos L).le hh (Scales.one_lt_beta hq).le
  have hMargin:=hA L ((le_max_right L₀ A).trans hLower)
  have hSmall:136*Scales.h L^Scales.beta q<δ:=by
    have hb:=mul_le_mul_of_nonneg_left hPower (by norm_num:0≤(136:ℝ))
    linarith only [hMargin,hb,hδ]
  exact ⟨L,(le_max_left L₀ A).trans hLower,hL8,hL2,hSmall,hCore,hMargins,hVariance,hDistance,hTime,hBox⟩
end EulerLean.Patch.HierarchyOutgoingRemoteParameters
