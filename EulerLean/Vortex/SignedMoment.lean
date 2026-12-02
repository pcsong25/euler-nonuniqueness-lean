import EulerLean.Vortex.ConfigurationField
import EulerLean.Vortex.Outgoing
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Module

/-!
# The actual signed second moment of the four vortices

Source: Proposition2.4, equations(2.17),(2.22), PDF pp.17–18. Outer products
are genuine real rank-one operators on the Euclidean plane. This module
proves moment algebra, not a remote Taylor expansion or forcing estimate.
-/

noncomputable section

namespace EulerLean.Vortex.SignedMoment

open ConfigurationField

/-- The Euclidean outer product x⊗y, acting by v↦inner(y,v)x. -/
def tensor (x y : Plane) : Plane →L[ℝ] Plane := InnerProductSpace.rankOne ℝ x y

@[simp] theorem tensor_apply (x y v : Plane) : tensor x y v = inner ℝ y v • x := rfl

@[simp] theorem norm_tensor (x y : Plane) : ‖tensor x y‖ = ‖x‖ * ‖y‖ :=
  InnerProductSpace.norm_rankOne x y

theorem tensor_add_left (x y z : Plane) : tensor (x + y) z = tensor x z + tensor y z := by
  ext v
  simp only [tensor_apply, add_apply, smul_add]

theorem tensor_add_right (x y z : Plane) : tensor x (y + z) = tensor x y + tensor x z := by
  ext v
  simp only [tensor_apply, add_apply, inner_add_left, add_smul]

theorem tensor_sub_left (x y z : Plane) : tensor (x - y) z = tensor x z - tensor y z := by
  ext v
  simp only [tensor_apply, sub_apply, smul_sub]

theorem tensor_sub_right (x y z : Plane) : tensor x (y - z) = tensor x y - tensor x z := by
  ext v
  simp only [tensor_apply, sub_apply, inner_sub_left, sub_smul]

@[simp] theorem tensor_neg_left (x y : Plane) : tensor (-x) y = -tensor x y := by
  ext v
  simp only [tensor_apply, neg_apply, smul_neg]

@[simp] theorem tensor_neg_right (x y : Plane) : tensor x (-y) = -tensor x y := by
  ext v
  simp only [tensor_apply, neg_apply, inner_neg_left, neg_smul]

theorem tensor_smul_left (a : ℝ) (x y : Plane) : tensor (a • x) y = a • tensor x y := by
  ext v
  simp only [tensor_apply, smul_apply]
  exact smul_comm _ _ _

theorem tensor_smul_right (a : ℝ) (x y : Plane) : tensor x (a • y) = a • tensor x y := by
  ext v
  simp only [tensor_apply, smul_apply, inner_smul_left, conj_trivial, mul_smul]

/-- The actual signed second moment with the source labels (+,+,−,−). -/
def secondMoment (y : Configuration) : Plane →L[ℝ] Plane :=
  ∑ i : Fin 4, strength i • tensor (y i) (y i)

theorem secondMoment_eq (y : Configuration) :
    secondMoment y = tensor (y 0) (y 0) + tensor (y 1) (y 1) -
      tensor (y 2) (y 2) - tensor (y 3) (y 3) := by
  simp [secondMoment, strength, Fin.sum_univ_succ]
  module

/-- The genuine source central moment is 2(z⊗z−w⊗w). -/
theorem secondMoment_central (z w : Plane) :
    secondMoment (centralState z w) = (2 : ℝ) • (tensor z z - tensor w w) := by
  rw [secondMoment_eq]
  simp only [centralState_zero, centralState_one, centralState_two, centralState_three,
    tensor_neg_left, tensor_neg_right, neg_neg]
  module

/-- The cancellation exposing linear growth of the signed second moment. -/
theorem central_moment_pair_identity (z w : Plane) :
    secondMoment (centralState z w) =
      (2 : ℝ) • (tensor (Outgoing.pairMidpoint z w) (Outgoing.pairVector z w) +
        tensor (Outgoing.pairVector z w) (Outgoing.pairMidpoint z w)) := by
  rw [secondMoment_central]
  have hmid : Outgoing.pairMidpoint z w = (1 / 2 : ℝ) • (z + w) := by
    simp only [Outgoing.pairMidpoint, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hmid, Outgoing.pairVector, tensor_smul_left, tensor_smul_right,
    tensor_add_left, tensor_sub_right, tensor_sub_right,
    tensor_sub_left, tensor_add_right, tensor_add_right]
  module

/-- A quantitative tensor difference bound uses the genuine operator norm. -/
theorem norm_tensor_sub_le (x y x' y' : Plane) :
    ‖tensor x y - tensor x' y'‖ ≤ ‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖ := by
  have heq : tensor x y - tensor x' y' = tensor (x - x') y + tensor x' (y - y') := by
    rw [tensor_sub_left, tensor_sub_right]
    module
  rw [heq]
  exact (norm_add_le _ _).trans_eq (by rw [norm_tensor, norm_tensor])

/-- Zero signed mass makes the source impulse independent of a common translation. -/
theorem signedImpulse_translate (c : Plane) (y : Configuration) :
    signedImpulse (fun i => c + y i) = signedImpulse y := by
  simp only [signedImpulse_eq]
  module

/-- Translation of the actual second moment retains the impulse terms. -/
theorem secondMoment_translate (c : Plane) (y : Configuration) :
    secondMoment (fun i => c + y i) = secondMoment y +
      tensor (signedImpulse y) c + tensor c (signedImpulse y) := by
  simp only [secondMoment_eq, signedImpulse_eq, tensor_add_left, tensor_add_right,
    tensor_sub_left, tensor_sub_right]
  module

/-- Both cancellations, not just zero mass, are needed for moment independence. -/
theorem secondMoment_translate_of_zero_impulse (c : Plane) (y : Configuration)
    (hI : signedImpulse y = 0) : secondMoment (fun i => c + y i) = secondMoment y := by
  rw [secondMoment_translate, hI]
  have hleft : tensor 0 c = 0 := by ext v; simp [tensor_apply]
  have hright : tensor c 0 = 0 := by ext v; simp [tensor_apply]
  rw [hleft, hright, add_zero, add_zero]

/-- Real dilation carries two exact powers of the spatial scale. -/
theorem secondMoment_smul (a : ℝ) (y : Configuration) :
    secondMoment (fun i => a • y i) = a ^ 2 • secondMoment y := by
  simp only [secondMoment_eq, tensor_smul_left, tensor_smul_right, smul_smul]
  module

/-- The source circulations multiply the actual moment by γ. -/
theorem circulation_weighted_moment (γ : ℝ) (y : Configuration) :
    (∑ i : Fin 4, (γ * strength i) • tensor (y i) (y i)) = γ • secondMoment y := by
  simp only [secondMoment, Finset.smul_sum, smul_smul]

end EulerLean.Vortex.SignedMoment
