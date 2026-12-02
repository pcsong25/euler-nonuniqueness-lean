import EulerLean.Euler.CanonicalCurl
import EulerLean.Euler.CanonicalBounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Actual canonical velocity determines its L1 vorticity almost everywhere

Source PDF3/65–67, identification of a selected weak vorticity limit.
The origin-including canonical curl theorem gives PHYSICAL curl=2*pi*omega.
Its tested integrabilities precede the equal-velocity comparison. Primary
smooth-compact distribution test separation then identifies the original
L1 vorticities almost everywhere. The nonzero physical2*pi factor is kept
and cancelled explicitly; no normalized kernel or inverse-curl axiom is used.

The generic theorem assumes actual canonical singular-row witnesses, as
in Definition1.1. Its q>2 corollary DERIVES these witnesses from actual L1/Lq
membership for the literal canonical convolutions. No compact carrier,
mean zero, global velocity L2, strong density path, weak-class identity,
weak-star uniqueness or desired vorticity equality is assumed.
-/

namespace EulerLean.Euler.CanonicalVelocityInjectivity
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem of_canonical_rows {ω ν:Plane→ℝ} {u v:Plane→Plane}
    (hω:MemLp ω 1 volume) (hν:MemLp ν 1 volume)
    (hU:∀ᵐ x ∂volume,Integrable (fun y=>ω y • kernel (x-y)) volume ∧
      u x=∫y,ω y • kernel (x-y))
    (hV:∀ᵐ x ∂volume,Integrable (fun y=>ν y • kernel (x-y)) volume ∧
      v x=∫y,ν y • kernel (x-y)) (he:u=ᵐ[volume]v):ω=ᵐ[volume]ν:=by
  apply ae_eq_of_integral_contDiff_smul_eq (memLp_one_iff_integrable.mp hω).locallyIntegrable
    (memLp_one_iff_integrable.mp hν).locallyIntegrable
  intro ψ hψ hc
  have hA:=canonical_spatial_distributional_curl hω hU hψ hc
  have hB:=canonical_spatial_distributional_curl hν hV hψ hc
  have hD:(fun x=>fderiv ℝ ψ x (perp (u x)))=ᵐ[volume](fun x=>fderiv ℝ ψ x (perp (v x))):=by
    filter_upwards [he] with x hx
    rw [hx]
  have hi:=hA.2.2.symm.trans ((integral_congr_ae hD).trans hB.2.2)
  have hπ:2*Real.pi≠0:=mul_ne_zero (by norm_num) Real.pi_ne_zero
  simpa only [smul_eq_mul,mul_comm] using mul_left_cancel₀ hπ hi

theorem canonical_ae_injective {q:ℝ} (hq:2<q) {ω ν:Plane→ℝ}
    (hω1:MemLp ω 1 volume) (hωq:MemLp ω (ENNReal.ofReal q) volume)
    (hν1:MemLp ν 1 volume) (hνq:MemLp ν (ENNReal.ofReal q) volume)
    (he:canonicalVelocity ω=ᵐ[volume]canonicalVelocity ν):ω=ᵐ[volume]ν:=
  of_canonical_rows hω1 hν1
    (Eventually.of_forall fun x=>⟨integrable_vorticity_smul_kernel_of_two_lt hq hω1 hωq x,rfl⟩)
    (Eventually.of_forall fun x=>⟨integrable_vorticity_smul_kernel_of_two_lt hq hν1 hνq x,rfl⟩) he

end EulerLean.Euler.CanonicalVelocityInjectivity
