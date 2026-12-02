import EulerLean.Euler.CanonicalConvection
import EulerLean.Euler.CompactStreamCanonicalRecovery
import EulerLean.Euler.SmoothCanonicalDivCurl

/-!
# Rough relative convection tested against an actual compact stream

Source PDF p.86, the curl calculation preceding the relative projected
velocity equation. The two signed normalized vorticities need only be
in L1 and L-infinity. The exterior field is the ACTUAL J gradient of a
smooth compact scalar P. Its physical curl is retained and is generally
nonzero. The proved singular Green identity recovers it as the canonical
velocity of Delta P/(2*pi), with all singular rows integrable first.

The existing CanonicalConvection theorem already proves the genuine
rough smoothing limit. Applying it to omega_i+Delta P/(2*pi), then
subtracting the two actual integrable pairings, proves the conservative
relative convection curl identity. Its flux is exactly

  2*pi*((omega1-omega2)*(u1+V)+omega2*(u1-u2)) + curl(V)*(u1-u2).

In particular the exterior-curl contribution has its POSITIVE sign.
No rough pointwise derivative is assigned; the left side is the literal
relative momentum tensor tested against J grad psi. No individual global
L2 velocity, smooth rough source, relative PDE, pressure, energy law or
uniqueness is assumed. Conversion to a nonconservative weak-Jacobian
cross-advection and the projected time equation remain separate steps.
No new private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.RelativeConservativeCurl
open Set Filter MeasureTheory ConvectionIntegration PlanarConvection
open scoped ENNReal Topology

abbrev exterior := streamTest
abbrev exteriorVorticity := CompactStreamCanonicalRecovery.vorticity

/-- Actual physical curl of the compact stream, with the paper normalization. -/
theorem curl_exterior {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) (x : Plane) :
    curlMap (fderiv ℝ (exterior P) x) = 2 * Real.pi * exteriorVorticity P x := by
  have he : canonicalVelocity (exteriorVorticity P) = exterior P :=
    funext fun y => (CompactStreamCanonicalRecovery.canonicalVelocity_vorticity hP hcP y).2
  rw [← he]
  exact SmoothCanonicalDivCurl.curl_fderiv_canonicalVelocity
    (CompactStreamCanonicalRecovery.contDiff_vorticity hP)
    (CompactStreamCanonicalRecovery.hasCompactSupport_vorticity hcP) x

/-- Both singular rows are absolutely integrable before adding the sources. -/
theorem canonical_add_exterior {ω : Plane → ℝ} (h1 : MemLp ω 1 volume)
    (hTop : MemLp ω ⊤ volume) {P : Plane → ℝ}
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) (x : Plane) :
    canonicalVelocity (ω + exteriorVorticity P) x = canonicalVelocity ω x + exterior P x := by
  have hρ1 := CompactStreamCanonicalRecovery.memLp_vorticity hP hcP 1
  have hρT := CompactStreamCanonicalRecovery.memLp_vorticity hP hcP ⊤
  change (∫ y, (ω y + exteriorVorticity P y) • kernel (x-y)) = _
  simp_rw [add_smul]
  rw [integral_add (integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x)
    (integrable_vorticity_smul_kernel_of_memLp_one_top hρ1 hρT x)]
  rw [show (∫ y, exteriorVorticity P y • kernel (x-y)) = exterior P x from
    (CompactStreamCanonicalRecovery.canonicalVelocity_vorticity hP hcP x).2]
  rfl

/-- Literal weak relative momentum divergence against the compact stream test. -/
def relativeTensorTest (ω₁ ω₂ : Plane → ℝ) (V : Plane → Plane)
    (ψ : Plane → ℝ) (x : Plane) : ℝ :=
  CanonicalConvection.convectiveTest (canonicalVelocity ω₁ + V) (streamTest ψ) x -
    CanonicalConvection.convectiveTest (canonicalVelocity ω₂ + V) (streamTest ψ) x

/-- The exterior curl is retained with its actual positive sign. -/
def relativeFlux (ω₁ ω₂ : Plane → ℝ) (V : Plane → Plane) (x : Plane) : Plane :=
  (2 * Real.pi) • ((ω₁ x - ω₂ x) • (canonicalVelocity ω₁ x + V x) +
    ω₂ x • (canonicalVelocity ω₁ x - canonicalVelocity ω₂ x)) +
      curlMap (fderiv ℝ V x) • (canonicalVelocity ω₁ x - canonicalVelocity ω₂ x)

/-- Exact algebra after the exterior physical curl is genuinely identified. -/
theorem tested_flux_eq {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) (ω₁ ω₂ : Plane → ℝ) (ψ : Plane → ℝ) (x : Plane) :
    fderiv ℝ ψ x (relativeFlux ω₁ ω₂ (exterior P) x) = (2 * Real.pi) *
      ((ω₁ x + exteriorVorticity P x) * fderiv ℝ ψ x (canonicalVelocity ω₁ x + exterior P x) -
       (ω₂ x + exteriorVorticity P x) * fderiv ℝ ψ x (canonicalVelocity ω₂ x + exterior P x)) := by
  have hv : relativeFlux ω₁ ω₂ (exterior P) x = (2 * Real.pi) •
      ((ω₁ x + exteriorVorticity P x) • (canonicalVelocity ω₁ x + exterior P x) -
       (ω₂ x + exteriorVorticity P x) • (canonicalVelocity ω₂ x + exterior P x)) := by
    unfold relativeFlux
    rw [curl_exterior hP hcP]
    module
  rw [hv, map_smul, map_sub, map_smul, map_smul]
  rfl


/-- Existing genuine rough convolution limits give both tested integrabilities before subtraction. -/
theorem relative_convection_test {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    {P ψ : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (relativeTensorTest ω₁ ω₂ (exterior P) ψ) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (relativeFlux ω₁ ω₂ (exterior P) x)) volume ∧
      (∫ x, relativeTensorTest ω₁ ω₂ (exterior P) ψ x) =
        -(∫ x, fderiv ℝ ψ x (relativeFlux ω₁ ω₂ (exterior P) x)) := by
  have hρ1 := CompactStreamCanonicalRecovery.memLp_vorticity hP hcP 1
  have hρT := CompactStreamCanonicalRecovery.memLp_vorticity hP hcP ⊤
  have hA := CanonicalConvection.canonical_convection_stream_test
    (h₁1.add hρ1) (h₁T.add hρT) hψ hcψ
  have hB := CanonicalConvection.canonical_convection_stream_test
    (h₂1.add hρ1) (h₂T.add hρT) hψ hcψ
  have he₁ : canonicalVelocity (ω₁ + exteriorVorticity P) = canonicalVelocity ω₁ + exterior P :=
    funext (canonical_add_exterior h₁1 h₁T hP hcP)
  have he₂ : canonicalVelocity (ω₂ + exteriorVorticity P) = canonicalVelocity ω₂ + exterior P :=
    funext (canonical_add_exterior h₂1 h₂T hP hcP)
  rw [he₁] at hA
  rw [he₂] at hB
  simp only [Pi.add_apply] at hA hB
  have hFlux : (fun x => fderiv ℝ ψ x (relativeFlux ω₁ ω₂ (exterior P) x)) =
      fun x => (2 * Real.pi) *
        ((ω₁ x + exteriorVorticity P x) * fderiv ℝ ψ x (canonicalVelocity ω₁ x + exterior P x) -
         (ω₂ x + exteriorVorticity P x) * fderiv ℝ ψ x (canonicalVelocity ω₂ x + exterior P x)) :=
    funext (tested_flux_eq hP hcP ω₁ ω₂ ψ)
  refine ⟨hA.1.sub hB.1, ?_, ?_⟩
  · rw [hFlux]
    exact (hA.2.1.sub hB.2.1).const_mul (2 * Real.pi)
  · rw [hFlux, integral_const_mul, integral_sub hA.2.1 hB.2.1]
    change (∫ x, inner ℝ (canonicalVelocity ω₁ x + exterior P x)
        (fderiv ℝ (streamTest ψ) x (canonicalVelocity ω₁ x + exterior P x)) -
      inner ℝ (canonicalVelocity ω₂ x + exterior P x)
        (fderiv ℝ (streamTest ψ) x (canonicalVelocity ω₂ x + exterior P x))) = _
    rw [integral_sub hA.1 hB.1]
    rw [hA.2.2,hB.2.2]
    ring

end EulerLean.Euler.RelativeConservativeCurl
