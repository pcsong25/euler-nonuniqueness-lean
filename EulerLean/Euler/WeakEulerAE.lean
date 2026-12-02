import EulerLean.Euler.WeakEquation
import EulerLean.Foundation.Plane

/-!
# The genuine unforced Euler equations survive a spacetime-null velocity change

Source PDF3/65, representative handling in Definition1.1 and selected-limit
compactness. The velocity changes only on an actual null set for the original
open spacetime measure; the pressure stays LITERAL. Local integrability of
both velocity and its square, tested integrability, the quadratic momentum
identity and incompressibility all transfer by actual AE congruence.

The tested densities agree AE before their integrals are compared; no
nonintegrable identity is interpreted through a totalized integral. This
selects no new representative, pressure, flow or compactness subsequence,
and assumes no equation for the changed field. It is the PDE congruence
adapter for retaining an originally supplied selected velocity representative.
-/

namespace EulerLean.WeakEquation
open Set Filter MeasureTheory

theorem LocalEulerIntegrability.congr_velocity {u v:ℝ→Plane→Plane} {P:ℝ→Plane→ℝ}
    (h:LocalEulerIntegrability u P)
    (he:Function.uncurry u=ᵐ[spacetimeVolume]Function.uncurry v):
    LocalEulerIntegrability v P:=by
  refine ⟨LocallyIntegrableOn.congr he h.velocity,?_,h.pressure⟩
  apply LocallyIntegrableOn.congr _ h.velocity_sq
  filter_upwards [he] with z hz
  exact congrArg (fun w:Plane => ‖w‖^2) hz

theorem HasWeakEulerMomentum.congr_velocity {u v:ℝ→Plane→Plane} {P:ℝ→Plane→ℝ}
    (h:HasWeakEulerMomentum u P)
    (he:Function.uncurry u=ᵐ[spacetimeVolume]Function.uncurry v):
    HasWeakEulerMomentum v P:=by
  have ht (φ:ℝ×Plane→Plane):momentumDensity u P φ=ᵐ[spacetimeVolume]momentumDensity v P φ:=by
    filter_upwards [he] with z hz
    simp only [momentumDensity,show u z.1 z.2=v z.1 z.2 from hz]
  refine ⟨h.locallyIntegrable.congr_velocity he,fun φ hφ => (h.tested_integrable φ hφ).congr (ht φ),?_⟩
  intro φ hφ
  exact (integral_congr_ae (ht φ)).symm.trans (h.momentum_eq φ hφ)

theorem IsWeaklyDivergenceFree.congr_velocity {u v:ℝ→Plane→Plane}
    (h:IsWeaklyDivergenceFree u)
    (he:Function.uncurry u=ᵐ[spacetimeVolume]Function.uncurry v):
    IsWeaklyDivergenceFree v:=by
  have ht (ψ:ℝ×Plane→ℝ):divergenceDensity u ψ=ᵐ[spacetimeVolume]divergenceDensity v ψ:=by
    filter_upwards [he] with z hz
    simp only [divergenceDensity,show u z.1 z.2=v z.1 z.2 from hz]
  refine ⟨LocallyIntegrableOn.congr he h.locallyIntegrable,
    fun ψ hψ => (h.tested_integrable ψ hψ).congr (ht ψ),?_⟩
  intro ψ hψ
  exact (integral_congr_ae (ht ψ)).symm.trans (h.divergence_eq ψ hψ)

theorem IsWeakEuler.congr_velocity {u v:ℝ→Plane→Plane} {P:ℝ→Plane→ℝ}
    (h:IsWeakEuler u P)
    (he:Function.uncurry u=ᵐ[spacetimeVolume]Function.uncurry v):IsWeakEuler v P:=
  ⟨h.1.congr_velocity he,h.2.congr_velocity he⟩

end EulerLean.WeakEquation
