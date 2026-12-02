import EulerLean.Patch.ExteriorMaterialRate

/-!
# The physical signed circulation in the material-row bound

Source: PDF pages 31--32, each transported source component has total
variation Gamma_k. Positivity and unit mass concern the actual probability
tag; its physical circulation is Gamma*epsilon, with |epsilon|=1. Genuine
L1 precedes that total variation identity. Substitution in the ORIGINAL
D2K material-row theorem retains exactly Gamma and Gamma squared, without
using the density peak value or a boundary self-speed estimate.

The geometric nonself difference and actual velocity decomposition remain
explicit in this component adapter; neither time differentiability nor a
bootstrap estimate is assigned by the adapter.
-/

noncomputable section
namespace EulerLean.Patch.SignedProbabilityMaterial
open Set MeasureTheory Euler
open scoped ENNReal

theorem norm_mass {μ:Plane→ℝ} (hμ:Integrable μ volume)
    (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {Γ ε:ℝ} (hΓ:0≤Γ) (hε:|ε|=1):
    Integrable (fun y:Plane=>‖(Γ*ε)*μ y‖) volume ∧
      (∫y:Plane,‖(Γ*ε)*μ y‖)=Γ:=by
  have he:(fun y:Plane=>‖(Γ*ε)*μ y‖)=ᵐ[volume] (fun y=>Γ*μ y):=by
    filter_upwards [hpos] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hΓ,hε,
      abs_of_nonneg hy,mul_one]
  refine ⟨(hμ.const_mul Γ).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,hmass,mul_one]

theorem material_bound {μ:Plane→ℝ} (h1:MemLp μ 1 volume) (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {Γ ε:ℝ} (hΓ:0≤Γ) (hε:|ε|=1) {x b:Plane} {u w:Plane→Plane} {d B:ℝ}
    (hw:AEStronglyMeasurable w volume) (hd:0<d)
    (hgap:∀ᵐy ∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖)
    (hrel:∀ᵐy ∂(volume:Measure Plane),μ y≠0→‖b-w y‖≤B)
    (hfield:∀ᵐy ∂(volume:Measure Plane),(Γ*ε)*μ y≠0→
      u y=canonicalVelocity (fun z=>(Γ*ε)*μ z) y+w y):
    Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Γ*ε)*μ y) x b u) volume ∧
      ‖∫y:Plane,ExteriorMaterialRate.materialDensity (fun z=>(Γ*ε)*μ z) x b u y‖≤
        2*B*Γ/d^3+3*Γ^2/d^4:=by
  have hs1:MemLp (fun y=>(Γ*ε)*μ y) 1 volume:=h1.const_mul (Γ*ε)
  have hsTop:MemLp (fun y=>(Γ*ε)*μ y) ⊤ volume:=hTop.const_mul (Γ*ε)
  have hsgap:∀ᵐy ∂(volume:Measure Plane),(Γ*ε)*μ y≠0→d≤‖x-y‖:=by
    filter_upwards [hgap] with y hy hn
    exact hy (right_ne_zero_of_mul hn)
  have hsrel:∀ᵐy ∂(volume:Measure Plane),(Γ*ε)*μ y≠0→‖b-w y‖≤B:=by
    filter_upwards [hrel] with y hy hn
    exact hy (right_ne_zero_of_mul hn)
  have hh:=ExteriorMaterialRate.material_split_bound hs1 hsTop hw hd hsgap hsrel hfield
  have hm:=(norm_mass (memLp_one_iff_integrable.mp h1) hpos hmass hΓ hε).2
  refine ⟨hh.1,?_⟩
  simpa only [hm] using hh.2.2

end EulerLean.Patch.SignedProbabilityMaterial
