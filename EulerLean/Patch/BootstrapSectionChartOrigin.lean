import EulerLean.Patch.BootstrapOriginalLowerData

/-! The two actual disk charts at physical time zero. Their origin
and real angular representatives are free. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionChartOrigin
open Set Filter Euler Vortex Scales BootstrapFinitePair
open HierarchySourceCurrentWeightedDefectC1

def AtOrigin {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) : Prop :=
  ∀mode:Fin 2,∃u φ:ℝ, |u|≤1/16 ∧
    axes q L n (tags h mode) 0=FullChartSmooth.inverseTuple ((1,u,0),(φ,0))

theorem eventually_lower {q:ℝ} (h3:3≤q) (P:ℝ) :
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      BootstrapOriginalLowerData.Data h P n → AtOrigin h n := by
  filter_upwards [ReferenceBox.eventually_all_small h3 (abs_nonneg P) (by norm_num:(0:ℝ)<1/16)] with L hsmall
  intro N n hq h hd mode
  obtain ⟨u,φ,hu,haxes⟩:=BootstrapOriginalLowerData.chart_at h3 hd (le_refl n)
  have hw:0≤ReferenceBox.width q L n:=by unfold ReferenceBox.width;positivity [tau_pos q L n,h_pos L]
  exact ⟨u,φ,(hu.trans (mul_le_mul_of_nonneg_right (le_abs_self P) hw)).trans (hsmall.2 n).le,haxes mode⟩

theorem eventually_prepared {q:ℝ} (h3:3≤q) (P:ℝ) :
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {v:VortexState} {ψ:ℝ},
      Prepared h P v ψ → n<N → AtOrigin h n := by
  filter_upwards [eventually_lower h3 P] with L hl
  intro N n hq h v ψ hp hn
  exact hl (BootstrapOriginalLowerData.of_prepared h3 hp hn)

end EulerLean.Patch.BootstrapSectionChartOrigin
