import EulerLean.Patch.HierarchyOutgoingPairGroupedCostC1
import EulerLean.Scales.TriggeredOutgoingContinuationParameters

/-! The mixed-stage top uses the actual support gap ap/4.
The exact unfixed pair choice precedes the common section and source. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.MixedTopOutgoingParameters
open Filter Vortex
open scoped Topology

/-- A numeric threshold for the literal original pair witnesses, not an
identification with independently chosen ordinary-donor constants. -/
theorem exists_threshold {q rn ap δ : ℝ} (hq : 3≤q)
    (hrn : 0<rn) (hap : 0<ap) (hapmax : ap≤1/2) (hrnmax : rn≤ap/64)
    (hδ : 0<δ) (B Kmin : ℝ) :
    let f := Patch.HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
      (by norm_num : (0:ℝ)≤2)
    let δPair := f.choose_spec.2.2.2.choose
    let ηPair := f.choose_spec.2.2.2.choose_spec.2.2.choose
    ∃ K₀ ≥ max 16 Kmin, ∀ K ≥ K₀, ∀ v : VortexState, ∀ Cstar ≥ (1:ℝ),
    ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, 0≤L₀ ∧ ∀ L ≥ L₀,
      (Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧
      (∀ n : ℕ,B*ReferenceBox.width q L n<1/16) ∧
      (∀ n : ℕ,0<eta q L n ∧ eta q L n<ηPair ∧ eta q L n<rn ∧ eta q L n<1) ∧
      (∀ n : ℕ,a q L n+max 2 ‖ConfigurationField.centralState v.1 v.2‖*d q L n≤δ*R L n/2) ∧
      136*h L^beta q<δ ∧ OutgoingPairConcentrationCostSmall.cost q L ap (ap/4) K<δPair ∧
      ∀ n : ℕ,Cstar*((eta q L n)^2+320*h L^beta q)≤1/8) ∧
      (136*h L^beta q+((25/8:ℝ)*K+2)*h L+(25/8:ℝ)*h L^(beta q-1)≤δ/2) ∧
      (∀ n : ℕ,136*h L^beta q+((25/8:ℝ)*K+2)*(d q L n/R L n)+
        (25/8:ℝ)*((d q L n/tau q L n)/R L n)≤δ/2) ∧
      ∀ n : ℕ,eta q L n<rn/2 := by
  let f := Patch.HierarchyOutgoingPairGroupedCostC1.exists_constants hrn hap hapmax hrnmax
    (by norm_num : (0:ℝ)≤2)
  exact TriggeredOutgoingContinuationParameters.exists_threshold hq hap
    (by positivity : 0<ap/4) f.choose_spec.2.2.2.choose_spec.1 hδ
    f.choose_spec.2.2.2.choose_spec.2.2.choose_spec.1 hrn B Kmin

end EulerLean.Scales.MixedTopOutgoingParameters
