import EulerLean.Scales.SourceEtaSmall
import EulerLean.Scales.ConcentricMarginParameters
import EulerLean.Patch.NonselfCentroidBallSpatial
import EulerLean.Vortex.ConfigurationField

/-!
# A prior uniform macro-carrier margin for the actual outgoing state

Source PDF23,28--30,69. The original outgoing state is fixed before ONE
large-L threshold and every index, cutoff, quiet parameter and angle.
The true coefficient is max(2,norm(centralState(v))); no small-chart size2
bound is substituted for the large top outgoing section.

Existing eta<=1, d_n<=h*R_n and genuine exponential decay give the literal
ALL-index margin a_n+max(2,norm(centralState(v)))*d_n<=delta*R_n/2.
Every larger L retains it, so its threshold can be fed to an existing
one-L selection after all source constants. No flow, stage, carrier,
phase, crossing or N-dependent scale choice is supplied or constructed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.TriggeredInitialCarrierParameters
open Set Filter Vortex
open scoped Topology

theorem eventually_initial_margin {q δ : ℝ} (hq : 3≤q) (hδ : 0<δ) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop, 0≤L ∧ ∀ n : ℕ,
      a q L n+max 2 ‖ConfigurationField.centralState v.1 v.2‖*d q L n≤δ*R L n/2 := by
  let C : ℝ := max 2 ‖ConfigurationField.centralState v.1 v.2‖
  have hC : 0≤C := (by norm_num : (0 : ℝ)≤2).trans (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    ConcentricMarginParameters.eventually_margin hδ (4*(1+C))] with L hL hMargin
  refine ⟨hL,fun n => ?_⟩
  have hEta : eta q L n≤1 :=
    (SourceEtaSmall.eta_le_etaStar hq hL n).trans (etaStar_le_one hq hL)
  have ha : a q L n≤d q L n := by
    exact mul_le_of_le_one_right (d_pos q L n).le hEta
  have hd := Patch.NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL n
  have hs := mul_le_mul_of_nonneg_right hMargin (R_pos L n).le
  change a q L n+C*d q L n≤δ*R L n/2
  calc
    _≤d q L n+C*d q L n := add_le_add ha le_rfl
    _=(1+C)*d q L n := by ring
    _≤(1+C)*(h L*R L n) := mul_le_mul_of_nonneg_left hd (by positivity)
    _≤δ*R L n/2 := by nlinarith only [hs]

theorem exists_threshold {q δ : ℝ} (hq : 3≤q) (hδ : 0<δ) (v : VortexState) (L₀ : ℝ) :
    ∃ Lmin : ℝ, L₀≤Lmin ∧ 0≤Lmin ∧ ∀ L : ℝ, Lmin≤L → ∀ n : ℕ,
      a q L n+max 2 ‖ConfigurationField.centralState v.1 v.2‖*d q L n≤δ*R L n/2 := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_initial_margin hq hδ v)
  refine ⟨max (max L₀ A) 0,(le_max_left _ _).trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro L hL
  exact (hA L ((le_max_right L₀ A).trans ((le_max_left _ _).trans hL))).2

end EulerLean.Scales.TriggeredInitialCarrierParameters
