import EulerLean.Scales.ExteriorClockCosts

/-!
# Exact companion costs in the ORIGINAL physical source clock

Source PDF23,31--32,41--42. The literal two-companion material bound
uses the honest ACTIVE gap ell=d*D/4 and aPole=ap*d/2. Under the ORIGINAL
tau=d^2/Gamma, its normalized coefficient is EXACTLY
6144/ap*D^-3+16384*(tau*m)*D^-2+1536*D^-4.
The independent frozen/receiving labels were retained in the actual
material producer; this scalar equality removes none of those data.

Ungrouped two-companion spatial caps give normalized32*D^-2 and256*D^-3,
whose squared Hessian cost is65536*D^-6. These are identities for literal
expressions, not assertions that an arbitrary field has these caps.
Actual spatial/material derivatives, active geometry, whole-union norms,
time integrability and concentration remain separate producers.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceOutgoingCompanionClock

/-- The full two-companion material bound in the original clock. -/
theorem material_clock {d Γ τ ap D m:ℝ} (hd:0<d) (hΓ:0<Γ) (hap:0<ap) (hD:0<D)
    (hτ:τ=d^2/Γ) :
    τ^2*(2*(2*(12*Γ/(ap*d/2))*Γ/(d*(D/4))^3+
      8*(64*m)*Γ/(d*(D/4))^2+3*Γ^2/(d*(D/4))^4))=
      6144/ap*((D^3)⁻¹)+16384*(τ*m)*((D^2)⁻¹)+1536*((D^4)⁻¹) := by
  rw [hτ]
  field_simp [hd.ne',hΓ.ne',hap.ne',hD.ne']
  ring

/-- Conservative ungrouped spatial caps suffice for a finite pair cost. -/
theorem spatial_clocks {d Γ τ D:ℝ} (hd:0<d) (hΓ:0<Γ) (hD:0<D) (hτ:τ=d^2/Γ) :
    τ*(2*Γ/(d*(D/4))^2)=32*((D^2)⁻¹) ∧
    τ*d*(4*Γ/(d*(D/4))^3)=256*((D^3)⁻¹) ∧
    (τ*d*(4*Γ/(d*(D/4))^3))^2=65536*((D^6)⁻¹) := by
  rw [hτ]
  constructor
  · field_simp [hd.ne',hΓ.ne',hD.ne']
    ring
  constructor
  · field_simp [hd.ne',hΓ.ne',hD.ne']
    ring
  · field_simp [hd.ne',hΓ.ne',hD.ne']
    ring
end EulerLean.Patch.SourceOutgoingCompanionClock
