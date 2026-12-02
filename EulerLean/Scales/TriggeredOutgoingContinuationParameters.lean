import EulerLean.Scales.TriggeredOutgoingInitialParameters
import EulerLean.Scales.OutgoingPairMacroMarginSmall

/-!
# One K-first threshold for the actual mixed continuation margins

Printed21--25,34--35,41--42,69. The ENTIRE initial numerical producer is
retained at its SAME K threshold and original r. After the state and growth
constant are fixed, genuine all-later macro and half-core thresholds are
merged before every index/cutoff/history. No PDE or stage law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.TriggeredOutgoingContinuationParameters
open Filter Vortex
open scoped Topology

theorem exists_threshold {q ap c δcost δ ηMax r : ℝ}
    (hq : 3 ≤ q) (hap : 0 < ap) (hc : 0 < c) (hCost : 0 < δcost)
    (hδ : 0 < δ) (hηMax : 0 < ηMax) (hr : 0 < r) (B Kmin : ℝ) :
    ∃ K₀ : ℝ, max 16 Kmin ≤ K₀ ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ v : VortexState, ∀ Cstar : ℝ, 1 ≤ Cstar → ∀ Lbase : ℝ,
        ∃ L₀ : ℝ, Lbase ≤ L₀ ∧ 0 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
          (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*alpha q*L ∧
          (∀ n : ℕ, B*ReferenceBox.width q L n < 1/16) ∧
          (∀ n : ℕ, 0 < eta q L n ∧ eta q L n < ηMax ∧ eta q L n < r ∧ eta q L n < 1) ∧
          (∀ n : ℕ, a q L n + max 2 ‖ConfigurationField.centralState v.1 v.2‖*d q L n ≤ δ*R L n/2) ∧
          136*h L^beta q < δ ∧
          OutgoingPairConcentrationCostSmall.cost q L ap c K < δcost ∧
          ∀ n : ℕ, Cstar*((eta q L n)^2+320*h L^beta q) ≤ 1/8) ∧
          (136*h L^beta q+((25/8:ℝ)*K+2)*h L+(25/8:ℝ)*h L^(beta q-1)≤δ/2) ∧
          (∀ n:ℕ,136*h L^beta q+((25/8:ℝ)*K+2)*(d q L n/R L n)+
            (25/8:ℝ)*((d q L n/tau q L n)/R L n)≤δ/2) ∧
          ∀ n:ℕ,eta q L n<r/2 := by
  obtain ⟨K₀,hK₀,hGiven⟩ := TriggeredOutgoingInitialParameters.exists_threshold
    hq hap hc hCost hδ hηMax hr B Kmin
  refine ⟨K₀,hK₀,?_⟩
  intro K hK v Cstar hCstar Lbase
  obtain ⟨Li,hLi,_,hInitial⟩ := hGiven K hK v Cstar hCstar Lbase
  have hK16 : 16≤K := (le_max_left 16 Kmin).trans (hK₀.trans hK)
  obtain ⟨Lm,hLm,_,hMacro⟩ :=
    OutgoingPairMacroMarginSmall.exists_threshold hq hK16 hδ Li
  obtain ⟨L₀,hL₀,hL₀0,hEta⟩ := SourceEtaSmall.exists_threshold hq (half_pos hr) Lm
  refine ⟨L₀,hLi.trans (hLm.trans hL₀),hL₀0,?_⟩
  intro L hL
  have hLmL : Lm≤L := hL₀.trans hL
  have hLiL : Li≤L := hLm.trans hLmL
  exact ⟨hInitial L hLiL,(hMacro L hLmL).1,(hMacro L hLmL).2,
    fun n=>(hEta L hL n).2.1⟩

end EulerLean.Scales.TriggeredOutgoingContinuationParameters
