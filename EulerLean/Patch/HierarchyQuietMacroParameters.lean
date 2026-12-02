import EulerLean.Scales.SourceMeanConfinementSmall
import EulerLean.Patch.HierarchyQuietMacroCarrierC1

/-!
# One prior threshold for the literal quiet macro-carrier margins

Source PDF p.34. The actual midpoint constant and provisional variance
constant are fixed BEFORE ONE threshold and every index/cutoff. Existing
uniform mean-error and concentric-radius margins are combined without a
new scale, decay foundation, trajectory or nonexit certificate.
The physical cost is normalized by the proved exact identity BEFORE
using its smallness. Every larger L retains the same literal margins.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietMacroParameters
open Filter
open scoped Topology

theorem exists_threshold {q Cvar δ r:ℝ} (hq:3≤q) (hCvar:0≤Cvar)
    (hδ:0<δ) (hr:0<r) (hrmax:r≤1/16) (L₀:ℝ):
    ∃Lmin:ℝ,L₀≤Lmin ∧ 0≤Lmin ∧ ∀L:ℝ,Lmin≤L→
      Real.log 8≤L ∧ Real.log 2≤3*Scales.alpha q*L ∧ ∀n:ℕ,
        ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
          Scales.h L^Scales.beta q*Scales.R L n+
          33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤
            δ*Scales.R L n/4) ∧
        ((2+r)*Scales.d q L n≤δ*Scales.R L n/2) ∧
        4*(Scales.d q L n*r)<δ*Scales.R L n:=by
  have hChi:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=
    (sq_nonneg _).trans (le_max_right _ _)
  obtain ⟨Lc,hLower,hLc0,hCost⟩:=Scales.SourceMeanConfinementSmall.exists_threshold
    hq hChi hCvar (by positivity : 0<δ/4) L₀
  obtain ⟨Lm,hLm⟩:=eventually_atTop.mp
    (Scales.ConcentricMarginParameters.eventually_margin hδ (4*(2+r)))
  obtain ⟨Ls,hLs⟩:=eventually_atTop.mp (Scales.eventually_scale_admissible hq)
  refine ⟨max Lc (max Lm Ls),hLower.trans (le_max_left _ _),hLc0.trans (le_max_left _ _),?_⟩
  intro L hL
  have hc:Lc≤L:=(le_max_left _ _).trans hL
  have hm:Lm≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hs:Ls≤L:=(le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0:0≤L:=hLc0.trans hc
  refine ⟨(hLs L hs).1,(hLs L hs).2,?_⟩
  intro n
  have hR:=Scales.R_pos L n
  have hd:=Scales.d_pos q L n
  have hPhysical:
      ((136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
        Scales.h L^Scales.beta q*Scales.R L n+
        33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2)/
          Scales.R L n<δ/4:=by
    rw [Scales.SourceMeanConfinementSmall.physical_cost_div_radius]
    exact hCost L hc n
  have hCostActual:=((div_lt_iff₀ hR).mp hPhysical).le
  have hRadial:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL0 n
  have hSize:(2+r)*Scales.d q L n≤δ*Scales.R L n/2:=by
    have h1:=mul_le_mul_of_nonneg_left hRadial (by linarith only [hr] : 0≤2+r)
    have h2:=mul_le_mul_of_nonneg_right (hLm L hm) hR.le
    nlinarith only [h1,h2]
  refine ⟨by nlinarith only [hCostActual],hSize,?_⟩
  have hCompare:=mul_le_mul_of_nonneg_right (by linarith only [hrmax] : 4*r≤2+r) hd.le
  nlinarith only [hSize,hCompare,mul_pos hδ hR]

end EulerLean.Patch.HierarchyQuietMacroParameters
