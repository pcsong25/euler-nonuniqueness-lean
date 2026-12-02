import EulerLean.Patch.WienerPhysicalDensityFlow
import EulerLean.Patch.WienerCoreIntervalField
import EulerLean.Euler.CanonicalAffineCore

/-!
# The SAME physical patch is the literal normalized core field

Source PDF85-86, the actual eta^2 time clock and eta spatial scale. The
physical vorticity is the already defined signed translated probability
density. Its actual core normalization is exactly epsilon times the SAME
selected pi^-1 radial indicator. This is a pointwise identity, including
the center. Genuine all-p memberships of every spatial slice follow from
the actual chart's C1 angular profile, without time continuity, smallness,
reality, transport or a current-norm certificate.

The actual singular-row integrability then precedes the normalized
canonical-velocity identity. The full moving-affine drift, with the SAME
literal mean subtracted, equals the original core-field definition at
EVERY real core time and point. The exterior scalar is evaluated in
physical coordinates; no moving-frame smoothness is needed. No flow
congruence, contour transport or Euler PDE is asserted by this static leaf.
-/

noncomputable section
namespace EulerLean.Patch.WienerPhysicalCoreIdentity
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem memLp_physical {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ)
    (g:ℝ→E) (c:ℝ→Plane) (τ:ℝ) (p:ENNReal):
    MemLp (WienerPhysicalDensityFlow.density hρ ε η g c τ) p volume := by
  have hR:Continuous (WienerRadialChart.radius hρ (coordinate hρ (g (τ/η^2)))):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ (g (τ/η^2))).continuous
  have hm:=SpatialLpScaling.memLp_density (inv_pos.mpr hη) 1
    (RadialExteriorOperator.memLp_density hR p)
  have hMP:MeasurePreserving (fun x:Plane=>x-c (τ/η^2)) volume volume:=by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-c (τ/η^2))
  exact (hm.comp_measurePreserving hMP).const_mul ε

theorem density_core {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ)
    (g:ℝ→E) (c:ℝ→Plane) (s:ℝ):
    CanonicalAffineCore.density η (c s) (WienerPhysicalDensityFlow.density hρ ε η g c (η^2*s))=
      fun y=>ε*RadialAreaCentroid.density (WienerCoreIntervalField.radius hρ g s) y := by
  have ht:η^2*s/η^2=s:=mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')
  funext y
  rw [CanonicalAffineCore.density_apply]
  simp only [WienerPhysicalDensityFlow.density,ht,TranslatedRadialDensityPath.density_eq,
    MovingAffineFlow.physical,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hη.ne',one_smul]
  change η^2*(ε*(η⁻¹^2*RadialAreaCentroid.density (WienerCoreIntervalField.radius hρ g s) y))=_
  calc
    _ = ε*((η*η⁻¹)^2*RadialAreaCentroid.density (WienerCoreIntervalField.radius hρ g s) y):=by ring
    _ = _:=by rw [mul_inv_cancel₀ hη.ne',one_pow,one_mul]

theorem canonical_core {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ)
    (g:ℝ→E) (c:ℝ→Plane) (s:ℝ) (y:Plane):
    Integrable (fun z:Plane=>(ε*RadialAreaCentroid.density (WienerCoreIntervalField.radius hρ g s) z) •
      kernel (y-z)) volume ∧
      η • canonicalVelocity (WienerPhysicalDensityFlow.density hρ ε η g c (η^2*s))
        (MovingAffineFlow.physical η (c s) y)=
      RadialCanonicalFlux.velocity ε (WienerCoreIntervalField.radius hρ g s) y := by
  have hh:=CanonicalAffineCore.canonical_density hη (c s)
    (memLp_physical hρ hη ε g c (η^2*s) 1)
    (memLp_physical hρ hη ε g c (η^2*s) 3) y
  rw [density_core hρ hη ε g c s] at hh
  exact ⟨hh.1,hh.2.symm⟩

theorem velocity_eq {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ)
    (g:ℝ→E) (c:ℝ→Plane) (P:ℝ×Plane→ℝ) (s:ℝ) (y:Plane):
    MovingAffineFlow.velocity η c (WienerCoreIntervalField.mean hρ η P g c)
      (PrescribedPatchWeakTransport.drift (WienerPhysicalDensityFlow.density hρ ε η g c)
        (StreamTestDerivatives.streamTest P)) s y=
      WienerCoreIntervalField.field hρ η ε P g c s y := by
  change η • (canonicalVelocity (WienerPhysicalDensityFlow.density hρ ε η g c (η^2*s))
    (MovingAffineFlow.physical η (c s) y)+StreamTestDerivatives.streamTest P
      (η^2*s,MovingAffineFlow.physical η (c s) y))-WienerCoreIntervalField.mean hρ η P g c s=_
  rw [smul_add,(canonical_core hρ hη ε g c s y).2]
  rfl

end EulerLean.Patch.WienerPhysicalCoreIdentity
