import EulerLean.Patch.FrozenComponentVelocity
import EulerLean.Patch.CanonicalHierarchyComponent
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual same-index relative speed for ANY frozen point set

Source PDF25--26,31--32,41--42. Both compared fields retain their actual
same-index canonical patch terms. Their WHOLE-four-removed remote field
is compared on the entire convex doubled macro ball, with genuine
spatial derivatives obtained before MVT. The point/patch frozen split
costs8*Gamma/aPole, the source's other three patches cost4*Gamma/aPole.
The actual remote distance factor is retained; no core self-speed or
relative-velocity certificate is assumed. The literal positive aPole is
not silently replaced by a centroid gap. This is static geometry and
integral calculus, not a material-time identity or pair budget.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SameIndexFrozenRelativeNonselfSpeed
open Set Filter MeasureTheory Euler

theorem active_relative_bound {q L δ aPole:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64) (ha:0<aPole)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (b:Fin 4→Plane) (P:Finset (Fin 4)) (i l:Fin 4) (Z:Plane)
    (h1:∀k≤N,∀j,MemLp (μ k j) 1 volume)
    (hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀j∈P.erase i,aPole≤‖b i-b j‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n j y≠0→aPole≤‖b i-y‖)
    (hsame:∀ᵐy∂(volume:Measure Plane),μ n l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz∂(volume:Measure Plane),μ n j z≠0→aPole≤‖y-z‖):
    (∀j∈Finset.univ\P,Integrable (fun y:Plane=>μ n j y • kernel (b i-y)) volume) ∧
    ∀ᵐy∂(volume:Measure Plane),μ n l y≠0→
      ‖FrozenComponentVelocity.physical q L N n ε μ b P i-
        HierarchyVelocitySplitting.nonself q L N n l ε μ y‖≤
        12*Scales.Gamma q L n/aPole+64*Scales.h L^Scales.beta q*‖b i-y‖:=by
  let V:=HierarchyExteriorFiniteGradient.field q L N n ε μ
  let S:=Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
  have hInt (k:ℕ) (hk:k≤N) (j:Fin 4):Integrable (μ k j) volume:=
    memLp_one_iff_integrable.mp (h1 k hk j)
  have hGrad (x:Plane) (hx:x∈S):=
    HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ hδmax hnN ε hε μ Z x
      hInt hpos hmass hcarrier hx
  have hLip (y:Plane) (hy:y∈S):‖V (b i)-V y‖≤64*Scales.h L^Scales.beta q*‖b i-y‖:=
    (convex_closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hGrad x hx).2.1.differentiableAt) (fun x hx=>(hGrad x hx).2.2) hy hbi
  have hAt:=FrozenComponentVelocity.internal_bound (Scales.Gamma_pos q L n).le ha ε hε
    (μ n) b P i hpoint (fun j _=>hInt n hnN j) (fun j _=>hpos n hnN j)
    (fun j _=>hmass n hnN j) hpatch
  refine ⟨hAt.1,?_⟩
  filter_upwards [hcarrier n hnN l,hsame] with y hycarrier hygeometry hyactive
  have hy:y∈Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    by_contra hn
    exact hyactive (hycarrier hn)
  have hy2:y∈S:=Metric.closedBall_subset_closedBall
    (by nlinarith only [mul_nonneg hδ (Scales.R_pos L n).le]) hy
  have hRest:=SeparatedCanonicalSpeed.four_component_bound (Finset.univ.erase l) ε hε (μ n)
    (Scales.Gamma_pos q L n).le ha y (fun j _=>hInt n hnN j) (fun j _=>hpos n hnN j)
    (fun j _=>hmass n hnN j) (hygeometry hyactive)
  have hEq:FrozenComponentVelocity.physical q L N n ε μ b P i-
      HierarchyVelocitySplitting.nonself q L N n l ε μ y=
      (V (b i)-V y)+FrozenComponentVelocity.internal (Scales.Gamma q L n) ε (μ n) b P i-
        ∑j∈Finset.univ.erase l,(Scales.Gamma q L n*ε j) • canonicalVelocity (μ n j) y:=by
    change FrozenComponentVelocity.internal (Scales.Gamma q L n) ε (μ n) b P i+V (b i)-
      (V y+_)=_
    rw [sub_add_eq_sub_sub,add_comm (FrozenComponentVelocity.internal (Scales.Gamma q L n) ε (μ n) b P i),add_sub_right_comm]
  rw [hEq]
  have hBound:=((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (hLip y hy2) hAt.2) hRest.2)
  apply hBound.trans_eq
  rw [add_assoc,←add_div,←add_mul]
  norm_num only [show (8:ℝ)+4=12 by norm_num]
  exact add_comm _ _

end EulerLean.Patch.SameIndexFrozenRelativeNonselfSpeed
