/-
Actual off-source div and physical curl of the original kernel integral.
The genuine singular and operator rows are L1 by the audited dominated
derivative theorem BEFORE bounded div/curl maps commute with integration.
Their exact zero values follow from the actual anti-linear kernel gradient.
The active-source pole gap is geometric; no analytic, derivative, vorticity
PDE or omitted distributional source identity is assumed. This is pointwise
off-source calculus, including inactive labels at the totalized pole.
-/
import EulerLean.Euler.OffSourceKernelIntegral
import EulerLean.Euler.PlanarDivCurl

noncomputable section
namespace EulerLean.Euler.OffSourceKernelDivCurl
open Set Filter MeasureTheory KernelGradient PlanarDivCurl PlanarConvection
open scoped Topology

theorem divergence_antiLinear (c:Plane):divergenceMap (antiLinear c)=0:=by
  change ((antiLinear c) 1).re+((antiLinear c) Complex.I).im=0
  simp [antiLinear_apply,Complex.mul_im]

theorem curl_antiLinear (c:Plane):curlMap (antiLinear c)=0:=by
  rw [curlMap_apply]
  simp [antiLinear_apply,Complex.mul_re]

theorem hasFDerivAt_div_curl {α:Type*} [MeasurableSpace α] {m:Measure α}
    {ω:α→ℝ} (hω:Integrable ω m) {p:α→Plane} (hp:AEMeasurable p m)
    {x:Plane} {d:ℝ} (hd:0<d) (hsep:∀ᵐy∂m,ω y≠0→d≤‖x-p y‖):
    let u:=fun z:Plane=>∫y,ω y • kernel (z-p y) ∂m
    Integrable (fun y=>ω y • kernel (x-p y)) m ∧
      HasFDerivAt u (∫y,ω y • gradient (x-p y) ∂m) x ∧
      divergenceMap (fderiv ℝ u x)=0 ∧curlMap (fderiv ℝ u x)=0:=by
  have hb:=OffSourceKernelIntegral.hasFDerivAt hω hp hd hsep
  have hMap (L:(Plane→L[ℝ]Plane)→L[ℝ]ℝ) (hL:∀z,L (gradient z)=0):
      L (fderiv ℝ (fun z:Plane=>∫y,ω y • kernel (z-p y) ∂m) x)=0:=by
    rw [hb.2.2.fderiv,←L.integral_comp_comm hb.2.1]
    have he:(fun y=>L (ω y • gradient (x-p y)))=fun _=>(0:ℝ):=by
      funext y
      rw [map_smul,hL,smul_zero]
    rw [he,integral_zero]
  exact ⟨hb.1,hb.2.2,hMap divergenceMap (fun z=>divergence_antiLinear _),
    hMap curlMap (fun z=>curl_antiLinear _)⟩

end EulerLean.Euler.OffSourceKernelDivCurl
