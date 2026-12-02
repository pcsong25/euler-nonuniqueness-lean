import EulerLean.Patch.SameCenteredCanonicalDifference

/-!
# Static source (3.18) for ORIGINAL material tags at one common center

Only the actual AE representation of each original density by the proved
radial probability chart is supplied. Their original centers may differ.
The physical kernel rows of the original densities are genuinely L1 by
AE congruence BEFORE any canonical identity is asserted. Exact physical
Jacobian identities then prove, at EVERY observer, that translating each
original velocity from its own center to ONE chosen common center equals
the same literal chart velocity used in the static kernel comparison.

The resulting ORIGINAL translated velocity difference is genuinely twice
Frechet differentiable off the patches and satisfies all three source
orders0,1,2 estimates, with the absolute physical circulation factor and
no1/(2pi). Global function equality, not merely per-point or AE equality
of velocity values, transfers the actual Jacobian and Hessian. No original
centroid, field-identity, derivative, velocity-difference, material-rate or
proportional dynamic estimate is supplied as an oracle. The AE density
representations are honest outputs of the actual material-patch factory;
constructing a uniform analytic lifetime or dynamic graph comparison
remains separate from this static selected-slice application.
-/

noncomputable section
namespace EulerLean.Patch.SameCenteredMaterialVelocityDifference
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology
local notation "E" => Space ℤ

theorem recentered_eq {a:ℝ} (ha:0<a) {R:ℝ→ℝ} (hR:Continuous R)
    {μ:Plane→ℝ} (b c:Plane)
    (hμ:μ=ᵐ[volume] TranslatedRadialDensityPath.density a b R) (Γ:ℝ) (x:Plane):
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x+b-c-y)) volume ∧
    canonicalVelocity (fun y=>Γ*μ y) (x+b-c)=
      canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a c R y) x := by
  have hB:=RadialPhysicalKernelIntegral.canonical_eq_core ha hR b (x+b-c)
  have hC:=RadialPhysicalKernelIntegral.canonical_eq_core ha hR c x
  have he:(fun y:Plane=>(Γ*μ y) • kernel (x+b-c-y))=ᵐ[volume]
      fun y=>Γ • (TranslatedRadialDensityPath.density a b R y • kernel (x+b-c-y)):=by
    filter_upwards [hμ] with y hy
    rw [hy,mul_smul]
  have hi:Integrable (fun y:Plane=>(Γ*μ y) • kernel (x+b-c-y)) volume:=by
    apply (hB.1.smul Γ).congr
    filter_upwards [he] with y hy
    exact hy.symm
  refine ⟨hi,?_⟩
  change (∫y:Plane,(Γ*μ y) • kernel (x+b-c-y))=_
  rw [integral_congr_ae he,integral_smul]
  simp only [canonicalVelocity,mul_smul,integral_smul]
  change Γ • canonicalVelocity (TranslatedRadialDensityPath.density a b R) (x+b-c)=
    Γ • canonicalVelocity (TranslatedRadialDensityPath.density a c R) x
  rw [hB.2.2,hC.2.2]
  congr 1
  have hx:x+b-c-b=x-c:=by abel
  simp only [hx]

theorem bounds_of_ae_charts {ρ a:ℝ} (hρ:0≤ρ) (ha:0<a) (Γ:ℝ)
    (b₁ b₂ b x:Plane) (hfar:4*a≤‖x-b‖) (g h:E) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgHigh:WienerProjections.low g=0) (hgReal:WienerReality.reality g=g)
    (hhHigh:WienerProjections.low h=0) (hhReal:WienerReality.reality h=h)
    {μ ν:Plane→ℝ}
    (hμ:μ=ᵐ[volume] TranslatedRadialDensityPath.density a b₁
      (WienerRadialChart.radius hρ (coordinate hρ g)))
    (hν:ν=ᵐ[volume] TranslatedRadialDensityPath.density a b₂
      (WienerRadialChart.radius hρ (coordinate hρ h))):
    let u:Plane→Plane:=fun z=>canonicalVelocity (fun y=>Γ*μ y) (z+b₁-b)-
      canonicalVelocity (fun y=>Γ*ν y) (z+b₂-b)
    Integrable (fun y:Plane=>(Γ*μ y) • kernel (x+b₁-b-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*ν y) • kernel (x+b₂-b-y)) volume ∧
    DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
    ‖u x‖≤|Γ| *(4224*a^2/‖x-b‖^3)*‖g-h‖ ∧
    ‖fderiv ℝ u x‖≤|Γ| *(4224*a^2/‖x-b‖^4)*‖g-h‖ ∧
    ‖fderiv ℝ (fderiv ℝ u) x‖≤|Γ| *(8448*a^2/‖x-b‖^5)*‖g-h‖ := by
  have hR:Continuous (WienerRadialChart.radius hρ (coordinate hρ g)):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ g).continuous
  have hS:Continuous (WienerRadialChart.radius hρ (coordinate hρ h)):=
    (WienerAreaChartGeometry.contDiff_one_radius hρ h).continuous
  have hG:=recentered_eq ha hR b₁ b hμ Γ
  have hH:=recentered_eq ha hS b₂ b hν Γ
  have he:(fun z:Plane=>canonicalVelocity (fun y=>Γ*μ y) (z+b₁-b)-
      canonicalVelocity (fun y=>Γ*ν y) (z+b₂-b))=
      fun z=>canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b
          (WienerRadialChart.radius hρ (coordinate hρ g)) y) z-
        canonicalVelocity (fun y=>Γ*TranslatedRadialDensityPath.density a b
          (WienerRadialChart.radius hρ (coordinate hρ h)) y) z:=by
    funext z
    rw [(hG z).2,(hH z).2]
  have hb:=SameCenteredCanonicalDifference.circulation_bounds hρ ha Γ b x hfar g h hg hh
    hgHigh hgReal hhHigh hhReal
  dsimp only
  refine ⟨(hG x).1,(hH x).1,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact hb.1
  · rw [he]
    exact hb.2.1
  · rw [(hG x).2,(hH x).2]
    exact hb.2.2.1
  · rw [he]
    exact hb.2.2.2.1
  · rw [he]
    exact hb.2.2.2.2

end EulerLean.Patch.SameCenteredMaterialVelocityDifference
