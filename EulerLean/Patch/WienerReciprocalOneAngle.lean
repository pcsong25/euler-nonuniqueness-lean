/-
The actual one-angle reciprocal from the proved Banach resolvent.
Weighted absolute summability is established before reconstruction and
convolution multiplication. The true product identity proves nonvanishing
and identifies the literal geometric-series remainder with (1+r)^-1-1.
This is fixed-graph calculus, not an inverse or contour-PDE assumption.
-/
import EulerLean.Patch.RadialExteriorStream
import EulerLean.Patch.WienerReciprocalLaw

noncomputable section
namespace EulerLean.Patch.WienerReciprocalOneAngle
open CircularMultiplier WienerProjections FourierReconstruction FourierReconstructionProduct
open WienerConvolution WienerReciprocalSeries
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)

theorem reconstruct_negative {f : ℤ→ℂ} (hf : Summable (fun m=>‖f m‖)) :
    reconstruct (-f)= -reconstruct f := by
  have he : (-f:ℤ→ℂ)=(-1:ℂ) • f := by simp
  rw [he,reconstruct_smul hf,neg_one_smul]

theorem actual_reciprocal {ρ : ℝ} (hρ : 0≤ρ) {f : ℤ→ℂ}
    (hf : Summable (fun m=>weight ρ 1 m*‖f m‖)) (hs : wienerNorm ρ 1 f≤1/2) :
    Summable (fun m=>weight ρ 1 m*‖remainder f m‖) ∧
      ∀θ:𝕋,1+reconstruct f θ≠0 ∧
        reconstruct (remainder f) θ=(1+reconstruct f θ)⁻¹-1 := by
  have h := WienerReciprocalLaw.resolvent (weight ρ 1) (one_le_weight hρ 1)
    (weight_submultiplicative hρ 1) f hf hs
  have hfn := (CircularLogSeriesVelocity.summability_of_weighted hρ hf).1
  have hrn := (CircularLogSeriesVelocity.summability_of_weighted hρ h.1).1
  have hcn := (summable_norm_convolution hfn hrn).1
  have hnn : Summable (fun m=>‖(-f) m‖) := by simpa using hfn
  refine ⟨h.1,?_⟩
  intro θ
  have he := congrArg (fun F:ℤ→ℂ=>reconstruct F θ) h.2
  rw [RadialNormalRemainderValue.reconstruct_sub hnn hcn,reconstruct_negative hfn,
    reconstruct_convolution hfn hrn] at he
  change reconstruct (remainder f) θ= -reconstruct f θ-reconstruct f θ*reconstruct (remainder f) θ at he
  have hp : (1+reconstruct f θ)*(1+reconstruct (remainder f) θ)=1 := by
    linear_combination he
  have hn : 1+reconstruct f θ≠0 := by
    intro hz
    rw [hz,zero_mul] at hp
    exact zero_ne_one hp
  refine ⟨hn,?_⟩
  field_simp [hn]
  linear_combination he

end EulerLean.Patch.WienerReciprocalOneAngle
