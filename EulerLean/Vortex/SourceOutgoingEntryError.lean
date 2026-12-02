import EulerLean.Vortex.NeighborMidpointComparison

/-!
# Literal outgoing pair errors from one centered configuration discrepancy

Source PDF41,60--61. The finite configuration norm controls every
original labeled coordinate. Common translation cancels from each pair
vector and subtracts once from each midpoint. Existing static pair and
midpoint bounds therefore give the actual summed error factors4 and2.
No symmetry, zero signed impulse, orbit, phase or evolution law is used.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingEntryError
open ConfigurationField GeneralPairs

theorem bounds {y z : Configuration} {a : Plane} {ε : ℝ}
    (hClose : ‖(fun i=>y i-a)-z‖≤ε) :
    0≤ε ∧ (‖d₁ y-d₁ z‖+‖d₂ y-d₂ z‖≤4*ε) ∧
      ‖m₁ y-a-m₁ z‖+‖m₂ y-a-m₂ z‖≤2*ε := by
  let yc : Configuration := fun i=>y i-a
  have hε : 0≤ε := (norm_nonneg (yc-z)).trans hClose
  have hcoord (i:Fin 4) : ‖yc i-z i‖≤ε :=
    (norm_le_pi_norm (yc-z) i).trans hClose
  have hPairs := ReferenceMargins.pair_difference_bounds hcoord
  have hMidpoints := NeighborMidpointComparison.midpoint_initial_differences yc z
  have hd₁ : d₁ yc=d₁ y := by
    dsimp only [d₁,yc];rw [sub_sub_sub_comm,sub_self,sub_zero]
  have hd₂ : d₂ yc=d₂ y := by
    dsimp only [d₂,yc];rw [sub_sub_sub_comm,sub_self,sub_zero]
  have hm₁ : m₁ yc=m₁ y-a := by dsimp only [m₁,yc];ring
  have hm₂ : m₂ yc=m₂ y-a := by dsimp only [m₂,yc];ring
  refine ⟨hε,?_,?_⟩
  · calc
      _=‖d₁ yc-d₁ z‖+‖d₂ yc-d₂ z‖ := by rw [hd₁,hd₂]
      _≤2*ε+2*ε := add_le_add hPairs.1 hPairs.2.1
      _=4*ε := by ring
  · calc
      _=‖m₁ yc-m₁ z‖+‖m₂ yc-m₂ z‖ := by rw [hm₁,hm₂]
      _≤‖yc-z‖+‖yc-z‖ := add_le_add hMidpoints.1 hMidpoints.2
      _≤ε+ε := add_le_add hClose hClose
      _=2*ε := by ring

end EulerLean.Vortex.SourceOutgoingEntryError
