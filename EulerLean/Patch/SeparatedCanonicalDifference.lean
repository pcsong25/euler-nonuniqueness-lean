/-
Two actual observation points for one transported source, PDF31.
The exact kernel difference uses the PRODUCT of the two endpoint pole
distances. This gives the three-group exterior velocity estimate without
assigning a gradient to any segment that crosses a smaller configuration.
Genuine integrability of both original rows precedes subtraction and the
norm bound; no L-infinity density, velocity identity or Lipschitz estimate
is supplied. The hierarchy corollary derives both gaps from the SAME
current localization translation and actual AE source carrier.
-/
import EulerLean.Patch.HierarchyExteriorGradient
import EulerLean.Foundation.KernelEstimates

noncomputable section
namespace EulerLean.Patch.SeparatedCanonicalDifference
open Set MeasureTheory Euler
open scoped ENNReal

theorem bound {μ:Plane→ℝ} (hμ:Integrable μ volume)
    (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {x x':Plane} {d d':ℝ} (hd:0<d) (hd':0<d')
    (hsep:∀ᵐy ∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖)
    (hsep':∀ᵐy ∂(volume:Measure Plane),μ y≠0→d'≤‖x'-y‖):
    Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ y • kernel (x'-y)) volume ∧
      Integrable (fun y:Plane=>μ y • (kernel (x-y)-kernel (x'-y))) volume ∧
      canonicalVelocity μ x-canonicalVelocity μ x'=
        ∫y:Plane,μ y • (kernel (x-y)-kernel (x'-y)) ∧
      ‖canonicalVelocity μ x-canonicalVelocity μ x'‖≤‖x-x'‖/(d*d'):=by
  have hI:Integrable (fun y:Plane=>μ y • kernel (x-y)) volume:=
    (HierarchyExteriorGradient.canonical_gradient_bound hμ hpos hmass hd hsep).1
  have hI':Integrable (fun y:Plane=>μ y • kernel (x'-y)) volume:=
    (HierarchyExteriorGradient.canonical_gradient_bound hμ hpos hmass hd' hsep').1
  have hD:Integrable (fun y:Plane=>μ y • (kernel (x-y)-kernel (x'-y))) volume:=by
    convert hI.sub hI' using 1
    funext y
    simp only [Pi.sub_apply,smul_sub]
  have hEq:canonicalVelocity μ x-canonicalVelocity μ x'=
      ∫y:Plane,μ y • (kernel (x-y)-kernel (x'-y)):=by
    change (∫y:Plane,μ y • kernel (x-y))-(∫y:Plane,μ y • kernel (x'-y))=_
    rw [←integral_sub hI hI']
    simp only [smul_sub]
  have hMajor:=hμ.mul_const (‖x-x'‖/(d*d'))
  have hPoint:∀ᵐy ∂(volume:Measure Plane),
      ‖μ y • (kernel (x-y)-kernel (x'-y))‖≤μ y*(‖x-x'‖/(d*d')):=by
    filter_upwards [hpos,hsep,hsep'] with y hy hs hs'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy]
    by_cases hz:μ y=0
    · simp only [hz,zero_mul,le_refl]
    · have hx:0<‖x-y‖:=hd.trans_le (hs hz)
      have hx':0<‖x'-y‖:=hd'.trans_le (hs' hz)
      rw [norm_kernel_sub (norm_pos_iff.mp hx) (norm_pos_iff.mp hx'),
        show (x-y)-(x'-y)=x-x' by abel]
      apply mul_le_mul_of_nonneg_left _ hy
      exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hd hd')
        (mul_le_mul (hs hz) (hs' hz) hd'.le hx.le)
  refine ⟨hI,hI',hD,hEq,?_⟩
  rw [hEq]
  calc
    _≤∫y:Plane,‖μ y • (kernel (x-y)-kernel (x'-y))‖:=norm_integral_le_integral_norm _
    _≤∫y:Plane,μ y*(‖x-x'‖/(d*d')):=integral_mono_ae hD.norm hMajor hPoint
    _=‖x-x'‖/(d*d'):=by rw [integral_mul_const,hmass,one_mul]

theorem source_bound {L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k j:ℕ} (hnj:n≠j) (hkj:k≠j) (Z x x':Plane) {μ:Plane→ℝ}
    (hμ:Integrable μ volume) (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y)
    (hmass:(∫y:Plane,μ y)=1)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx':x'∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k))
    (hcarrier:∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ y=0):
    Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ y • kernel (x'-y)) volume ∧
      ‖canonicalVelocity μ x-canonicalVelocity μ x'‖≤
        4*‖x-x'‖/(max (Scales.R L n) (Scales.R L j)*max (Scales.R L k) (Scales.R L j)):=by
  have hs:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnj Z x hx hcarrier
  have hs':=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hkj Z x' hx' hcarrier
  have hd:0<max (Scales.R L n) (Scales.R L j):=
    (Scales.R_pos L n).trans_le (le_max_left _ _)
  have hd':0<max (Scales.R L k) (Scales.R L j):=
    (Scales.R_pos L k).trans_le (le_max_left _ _)
  obtain ⟨hI,hI',_,_,hBound⟩:=bound hμ hpos hmass (half_pos hd) (half_pos hd') hs hs'
  refine ⟨hI,hI',?_⟩
  convert hBound using 1
  field_simp; ring

end EulerLean.Patch.SeparatedCanonicalDifference
