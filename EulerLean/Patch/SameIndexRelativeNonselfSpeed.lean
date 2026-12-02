import EulerLean.Patch.CanonicalHierarchyComponent
import EulerLean.Patch.SeparatedCanonicalSpeed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual same-index nonself speed difference with its distance factor

Source PDF p.32, the three companion sources in (4.5).
The remote finite field is differentiated from actual probability
carriers; the primary mean-value theorem applies on the SAME convex
receiving ball, with no segment crossing a different configuration.
The remaining two signed companion sums are bounded from actual pole
gaps. Thus the original nonself fields differ by at most
8*Gamma/d+64*h^beta*|b-y| on each active source.

There is NO distinct-index assumption or invocation of a cross-index
relative estimate. No gradient, speed or velocity-decomposition estimate
is an input. These are current spatial geometry and integral estimates;
no actual centroid jet, material derivative, or time smoothness follows.
-/

noncomputable section
namespace EulerLean.Patch.SameIndexRelativeNonselfSpeed
open Set MeasureTheory Euler

theorem active_relative_bound {q L δ d:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64) (hd:0<d)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (b:Plane) (i l:Fin 4) (Z:Plane)
    (h1:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hb:b∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpatch:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),μ n j y≠0→d≤‖b-y‖)
    (hsame:∀ᵐy ∂(volume:Measure Plane),μ n l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ n j z≠0→d≤‖y-z‖):
    ∀ᵐy ∂(volume:Measure Plane),μ n l y≠0→
      ‖HierarchyVelocitySplitting.nonself q L N n i ε μ b-
        HierarchyVelocitySplitting.nonself q L N n l ε μ y‖≤
        8*Scales.Gamma q L n/d+64*Scales.h L^Scales.beta q*‖b-y‖:=by
  let V:=HierarchyExteriorFiniteGradient.field q L N n ε μ
  let S:=Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
  have hGrad (x:Plane) (hx:x∈S):=
    HierarchyExteriorFiniteGradient.gradient_bound hq hL hsep hδ hδmax hnN ε hε μ Z x h1 hpos hmass hcarrier hx
  have hLip (y:Plane) (hy:y∈S):‖V b-V y‖≤64*Scales.h L^Scales.beta q*‖b-y‖:=by
    exact (convex_closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hGrad x hx).2.1.differentiableAt) (fun x hx=>(hGrad x hx).2.2) hy hb
  have hAt:=SeparatedCanonicalSpeed.four_component_bound (Finset.univ.erase i) ε hε (μ n)
    (Scales.Gamma_pos q L n).le hd b (fun j _=>h1 n hnN j) (fun j _=>hpos n hnN j)
    (fun j _=>hmass n hnN j) hpatch
  filter_upwards [hcarrier n hnN l,hsame] with y hycarrier hygeometry hyactive
  have hy:y∈Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    by_contra hn
    exact hyactive (hycarrier hn)
  have hy2:y∈S:=Metric.closedBall_subset_closedBall
    (by nlinarith only [mul_nonneg hδ (Scales.R_pos L n).le]) hy
  have hRest:=SeparatedCanonicalSpeed.four_component_bound (Finset.univ.erase l) ε hε (μ n)
    (Scales.Gamma_pos q L n).le hd y (fun j _=>h1 n hnN j) (fun j _=>hpos n hnN j)
    (fun j _=>hmass n hnN j) (hygeometry hyactive)
  have hEq:HierarchyVelocitySplitting.nonself q L N n i ε μ b-
      HierarchyVelocitySplitting.nonself q L N n l ε μ y=
      (V b-V y)+(∑j∈Finset.univ.erase i,(Scales.Gamma q L n*ε j) • canonicalVelocity (μ n j) b)-
        ∑j∈Finset.univ.erase l,(Scales.Gamma q L n*ε j) • canonicalVelocity (μ n j) y:=by
    dsimp only [HierarchyVelocitySplitting.nonself,V]
    abel
  rw [hEq]
  have hTriangle:= (norm_sub_le ((V b-V y)+
    ∑j∈Finset.univ.erase i,(Scales.Gamma q L n*ε j) • canonicalVelocity (μ n j) b)
      (∑j∈Finset.univ.erase l,(Scales.Gamma q L n*ε j) • canonicalVelocity (μ n j) y)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  exact hTriangle.trans ((add_le_add (add_le_add (hLip y hy2) hAt.2) hRest.2).trans_eq (by ring))

end EulerLean.Patch.SameIndexRelativeNonselfSpeed
