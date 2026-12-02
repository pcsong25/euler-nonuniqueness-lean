import EulerLean.Patch.HierarchyConfigurationSpeed
import EulerLean.Patch.HierarchyObservationDiameter
import EulerLean.Patch.FrozenComponentVelocity

/-!
# The actual frozen-observer versus source-nonself speed difference

Source PDF30--32, before the first material-gradient inequality (4.3).
The original finite fields are split into the SAME shared remote field,
the two cross configurations, and the source's same-index nonself sum.
Exact endpoint comparison controls the shared field without assigning a
gradient to a segment crossing another source. Actual point and active
patch pole gaps, not a relative-speed estimate, are the geometric inputs.
All companion patch fields and every other index are retained.

This is a spatial speed bound. It does not prove the geometric gaps,
identify a centroid ODE, or assert a material derivative or time smoothness.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyRelativeNonselfSpeed
open Set MeasureTheory Euler

private theorem norm_five_le (a b c d e:Plane):
    ‖a+b+c-d-e‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖:=by
  calc
    _≤‖a+b+c-d‖+‖e‖:=norm_sub_le _ _
    _≤(‖a+b+c‖+‖d‖)+‖e‖:=add_le_add (norm_sub_le _ _) le_rfl
    _≤((‖a+b‖+‖c‖)+‖d‖)+‖e‖:=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _≤_:=add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl

theorem relative_bound {q L δ dn dk:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hdn:0<dn) (hdk:0<dk) {n k N:ℕ} (hnN:n≤N) (hkN:k≤N) (hnk:n≠k)
    (hdnR:dn≤max (Scales.R L n) (Scales.R L k))
    (hdkR:dk≤max (Scales.R L n) (Scales.R L k))
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i l:Fin 4) (Z y:Plane)
    (hμ:∀j≤N,∀a,Integrable (μ j a) volume)
    (hpos:∀j≤N,∀a,∀ᵐz ∂(volume:Measure Plane),0≤μ j a z)
    (hmass:∀j≤N,∀a,(∫z:Plane,μ j a z)=1)
    (hcarrier:∀j≤N,∀a,∀ᵐz ∂(volume:Measure Plane),
      z∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j a z=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hy:y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k))
    (hpoint:∀j∈P.erase i,dn≤‖b i-b j‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐz ∂(volume:Measure Plane),μ n j z≠0→dn≤‖b i-z‖)
    (hsame:∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→dk≤‖y-z‖):
    ‖FrozenComponentVelocity.physical q L N n ε μ b P i-
      HierarchyVelocitySplitting.nonself q L N k l ε μ y‖≤
      128*(Scales.Gamma q L n/dn+Scales.Gamma q L k/dk+
        Scales.h L^Scales.beta q*max (Scales.R L n) (Scales.R L k)):=by
  let ell:=max (Scales.R L n) (Scales.R L k)
  have hObs:=FrozenComponentVelocity.internal_bound (Scales.Gamma_pos q L n).le hdn ε hε
    (μ n) b P i hpoint (fun j _=>hμ n hnN j) (fun j _=>hpos n hnN j)
    (fun j _=>hmass n hnN j) hpatch
  have hShared:=HierarchyObservationDiameter.shared_drift_bound hq hL hsep hδ hδmax hnN hkN
    ε hε μ Z (b i) y hμ hpos hmass hcarrier hbi hy
  have hK:=HierarchyConfigurationSpeed.configuration_bound (q:=q) hL hδ hδmax hnk ε hε μ Z (b i)
    (hμ k hkN) (hpos k hkN) (hmass k hkN) (hcarrier k hkN) hbi
  have hN:=HierarchyConfigurationSpeed.configuration_bound (q:=q) hL hδ hδmax hnk.symm ε hε μ Z y
    (hμ n hnN) (hpos n hnN) (hmass n hnN) (hcarrier n hnN) hy
  have hRest:=SeparatedCanonicalSpeed.four_component_bound (Finset.univ.erase l) ε hε (μ k)
    (Scales.Gamma_pos q L k).le hdk y
    (fun j _=>hμ k hkN j) (fun j _=>hpos k hkN j) (fun j _=>hmass k hkN j) hsame
  have hN':‖HierarchyVelocitySplitting.configuration q L ε μ n y‖≤8*Scales.Gamma q L n/ell:=by
    simpa only [ell,max_comm] using hN.2
  have hNk:Scales.Gamma q L n/ell≤Scales.Gamma q L n/dn:=
    div_le_div_of_nonneg_left (Scales.Gamma_pos q L n).le hdn hdnR
  have hKk:Scales.Gamma q L k/ell≤Scales.Gamma q L k/dk:=
    div_le_div_of_nonneg_left (Scales.Gamma_pos q L k).le hdk hdkR
  have hSwap:HierarchySharedVelocity.field q L N k n ε μ=
      HierarchySharedVelocity.field q L N n k ε μ:=by
    funext z
    simp only [HierarchySharedVelocity.field,Finset.erase_right_comm]
  have heq:FrozenComponentVelocity.physical q L N n ε μ b P i-
      HierarchyVelocitySplitting.nonself q L N k l ε μ y=
      (HierarchySharedVelocity.field q L N n k ε μ (b i)-
        HierarchySharedVelocity.field q L N n k ε μ y)+
      FrozenComponentVelocity.internal (Scales.Gamma q L n) ε (μ n) b P i+
      HierarchyVelocitySplitting.configuration q L ε μ k (b i)-
      HierarchyVelocitySplitting.configuration q L ε μ n y-
      (∑j∈Finset.univ.erase l,(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) y):=by
    rw [FrozenComponentVelocity.physical,HierarchyVelocitySplitting.nonself,
      HierarchyVelocitySplitting.exterior_split q L hkN hnk,
      HierarchyVelocitySplitting.exterior_split q L hnN hnk.symm,hSwap]
    abel
  rw [heq]
  have hTriangle:‖(HierarchySharedVelocity.field q L N n k ε μ (b i)-
      HierarchySharedVelocity.field q L N n k ε μ y)+
      FrozenComponentVelocity.internal (Scales.Gamma q L n) ε (μ n) b P i+
      HierarchyVelocitySplitting.configuration q L ε μ k (b i)-
      HierarchyVelocitySplitting.configuration q L ε μ n y-
      (∑j∈Finset.univ.erase l,(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) y)‖≤
      128*(Scales.h L^Scales.beta q*ell)+8*Scales.Gamma q L n/dn+
      8*Scales.Gamma q L k/ell+8*Scales.Gamma q L n/ell+4*Scales.Gamma q L k/dk:=by
    apply (norm_five_le _ _ _ _ _).trans
    nlinarith only [hShared,hObs.2,hK.2,hN',hRest.2]
  apply hTriangle.trans
  have hn0:0≤Scales.Gamma q L n/dn:=div_nonneg (Scales.Gamma_pos q L n).le hdn.le
  have hk0:0≤Scales.Gamma q L k/dk:=div_nonneg (Scales.Gamma_pos q L k).le hdk.le
  dsimp only [ell] at hNk hKk ⊢
  simp only [mul_div_assoc]
  nlinarith only [hNk,hKk,hn0,hk0]

theorem active_relative_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k N:ℕ} (hnN:n≤N) (hkN:k≤N) (hnk:n≠k)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i l:Fin 4) (Z:Plane)
    (hμ:∀j≤N,∀a,Integrable (μ j a) volume)
    (hpos:∀j≤N,∀a,∀ᵐz ∂(volume:Measure Plane),0≤μ j a z)
    (hmass:∀j≤N,∀a,(∫z:Plane,μ j a z)=1)
    (hcarrier:∀j≤N,∀a,∀ᵐz ∂(volume:Measure Plane),
      z∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j a z=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀j∈P.erase i,Scales.d q L n≤‖b i-b j‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐz ∂(volume:Measure Plane),
      μ n j z≠0→Scales.d q L n≤‖b i-z‖)
    (hsame:∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→Scales.d q L k≤‖y-z‖):
    ∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ‖FrozenComponentVelocity.physical q L N n ε μ b P i-
        HierarchyVelocitySplitting.nonself q L N k l ε μ y‖≤
        128*(Scales.Gamma q L n/Scales.d q L n+Scales.Gamma q L k/Scales.d q L k+
          Scales.h L^Scales.beta q*max (Scales.R L n) (Scales.R L k)):=by
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hdnR:Scales.d q L n≤max (Scales.R L n) (Scales.R L k):=
    (HierarchyConfigurationSpeed.d_le_radius hq hL0 n).trans (le_max_left _ _)
  have hdkR:Scales.d q L k≤max (Scales.R L n) (Scales.R L k):=
    (HierarchyConfigurationSpeed.d_le_radius hq hL0 k).trans (le_max_right _ _)
  filter_upwards [hcarrier k hkN l,hsame] with y hycarrier hygeometry hyactive
  have hy: y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
    by_contra hn
    exact hyactive (hycarrier hn)
  have hy2:y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=
    Metric.closedBall_subset_closedBall
      (by nlinarith only [mul_nonneg hδ (Scales.R_pos L k).le]) hy
  exact relative_bound hq hL hsep hδ hδmax (Scales.d_pos q L n) (Scales.d_pos q L k)
    hnN hkN hnk hdnR hdkR ε hε μ b P i l Z y hμ hpos hmass hcarrier hbi hy2
    hpoint hpatch (hygeometry hyactive)

/-- The source stage may supply only c_* times the hierarchy core radii.
This generic active-source form retains those actual geometric pole radii
instead of silently strengthening the gaps to the full d_n or d_k. -/
theorem active_relative_bound_of_pole_radii {q L δ dn dk:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hdn:0<dn) (hdk:0<dk) {n k N:ℕ} (hnN:n≤N) (hkN:k≤N) (hnk:n≠k)
    (hdnR:dn≤max (Scales.R L n) (Scales.R L k))
    (hdkR:dk≤max (Scales.R L n) (Scales.R L k))
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i l:Fin 4) (Z:Plane)
    (hμ:∀j≤N,∀a,Integrable (μ j a) volume)
    (hpos:∀j≤N,∀a,∀ᵐz ∂(volume:Measure Plane),0≤μ j a z)
    (hmass:∀j≤N,∀a,(∫z:Plane,μ j a z)=1)
    (hcarrier:∀j≤N,∀a,∀ᵐz ∂(volume:Measure Plane),
      z∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j a z=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀j∈P.erase i,dn≤‖b i-b j‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐz ∂(volume:Measure Plane),μ n j z≠0→dn≤‖b i-z‖)
    (hsame:∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→dk≤‖y-z‖):
    ∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ‖FrozenComponentVelocity.physical q L N n ε μ b P i-
        HierarchyVelocitySplitting.nonself q L N k l ε μ y‖≤
        128*(Scales.Gamma q L n/dn+Scales.Gamma q L k/dk+
          Scales.h L^Scales.beta q*max (Scales.R L n) (Scales.R L k)):=by
  filter_upwards [hcarrier k hkN l,hsame] with y hycarrier hygeometry hyactive
  have hy:y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
    by_contra hn
    exact hyactive (hycarrier hn)
  have hy2:y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=
    Metric.closedBall_subset_closedBall
      (by nlinarith only [mul_nonneg hδ (Scales.R_pos L k).le]) hy
  exact relative_bound hq hL hsep hδ hδmax hdn hdk hnN hkN hnk hdnR hdkR
    ε hε μ b P i l Z y hμ hpos hmass hcarrier hbi hy2 hpoint hpatch (hygeometry hyactive)

end EulerLean.Patch.HierarchyRelativeNonselfSpeed
