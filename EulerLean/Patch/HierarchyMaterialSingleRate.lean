import EulerLean.Patch.CanonicalHierarchyComponent
import EulerLean.Patch.HierarchyRelativeNonselfSpeed
import EulerLean.Patch.HierarchyMaterialArithmetic
import EulerLean.Patch.SignedProbabilityMaterial

/-!
# An actual signed finite-source material row from geometric data

Source: PDF pages 30--32, the first inequality of (4.3), one component.
The velocity is the ORIGINAL canonical convolution of the complete finite
signed density. Its decomposition and nonself measurability are proved;
the relative speed is derived from the current component geometry and
the actual frozen velocity, including the transported companion patches.
No velocity decomposition or relative-speed estimate is an input.

Same-index pole gaps retain a fixed factor 0<c<=1 times d_n and d_k.
The cross-index gap is ell/2. Genuine original D2K-row integrability and
the self antisymmetrization precede the numerical2048/c bound. The
density peak value and the component core support radius do not enter.
This is a fixed-time integral bound; identifying it as an actual material
time derivative and constructing the stopped geometric regime remain
separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyMaterialSingleRate
open Set MeasureTheory Euler
open scoped ENNReal

theorem bound {q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<c) (hc1:c≤1) {n k N:ℕ} (hnN:n≤N) (hkN:k≤N) (hnk:n≠k)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i l:Fin 4) (Z x:Plane)
    (h1:∀j≤N,∀a,MemLp (μ j a) 1 volume) (hTop:∀j≤N,∀a,MemLp (μ j a) ⊤ volume)
    (hpos:∀j≤N,∀a,∀ᵐy ∂(volume:Measure Plane),0≤μ j a y)
    (hmass:∀j≤N,∀a,(∫y:Plane,μ j a y)=1)
    (hcarrier:∀j≤N,∀a,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j a y=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀j∈P.erase i,c*Scales.d q L n≤‖b i-b j‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐy ∂(volume:Measure Plane),
      μ n j y≠0→c*Scales.d q L n≤‖b i-y‖)
    (hsame:∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→c*Scales.d q L k≤‖y-z‖):
    let ell:=max (Scales.R L n) (Scales.R L k)
    let ω:=fun y=>(Scales.Gamma q L k*ε l)*μ k l y
    let u:=canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ)
    let v:=FrozenComponentVelocity.physical q L N n ε μ b P i
    Integrable (ExteriorMaterialRate.materialDensity ω x v u) volume ∧
      ‖∫y:Plane,ExteriorMaterialRate.materialDensity ω x v u y‖≤
        (2048/c)*(Scales.Gamma q L k^2/ell^4+
          Scales.Gamma q L k*(Scales.Gamma q L n/Scales.d q L n+
            Scales.Gamma q L k/Scales.d q L k)/ell^3+
          Scales.h L^Scales.beta q*Scales.Gamma q L k/ell^2):=by
  let ell:=max (Scales.R L n) (Scales.R L k)
  have hell:0<ell:=(Scales.R_pos L n).trans_le (le_max_left _ _)
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hdn:0<Scales.d q L n:=Scales.d_pos q L n
  have hdk:0<Scales.d q L k:=Scales.d_pos q L k
  have hcn:c*Scales.d q L n≤ell:=
    (mul_le_mul_of_nonneg_right hc1 hdn.le).trans
      (by simpa only [one_mul] using (HierarchyConfigurationSpeed.d_le_radius hq hL0 n).trans (le_max_left _ _))
  have hck:c*Scales.d q L k≤ell:=
    (mul_le_mul_of_nonneg_right hc1 hdk.le).trans
      (by simpa only [one_mul] using (HierarchyConfigurationSpeed.d_le_radius hq hL0 k).trans (le_max_right _ _))
  have hrel:=HierarchyRelativeNonselfSpeed.active_relative_bound_of_pole_radii hq hL hsep hδ hδmax
    (mul_pos hc hdn) (mul_pos hc hdk) hnN hkN hnk hcn hck ε hε μ b P i l Z
    (fun j hj a=>memLp_one_iff_integrable.mp (h1 j hj a)) hpos hmass hcarrier hbi hpoint hpatch hsame
  have hB:128*(Scales.Gamma q L n/(c*Scales.d q L n)+
      Scales.Gamma q L k/(c*Scales.d q L k)+Scales.h L^Scales.beta q*ell)≤
      (128/c)*(Scales.Gamma q L n/Scales.d q L n+
        Scales.Gamma q L k/Scales.d q L k+Scales.h L^Scales.beta q*ell):=by
    calc
      _=(128/c)*(Scales.Gamma q L n/Scales.d q L n+
          Scales.Gamma q L k/Scales.d q L k+c*(Scales.h L^Scales.beta q*ell)):=by
        field_simp
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hc.le)
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc1
          (mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le hell.le)).trans_eq (one_mul _))
  have hrel':∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
      ‖FrozenComponentVelocity.physical q L N n ε μ b P i-
        HierarchyVelocitySplitting.nonself q L N k l ε μ y‖≤
        (128/c)*(Scales.Gamma q L n/Scales.d q L n+
          Scales.Gamma q L k/Scales.d q L k+Scales.h L^Scales.beta q*ell):=
    hrel.mono (fun _ hy hn=>(hy hn).trans hB)
  have hgap:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnk Z x hx (hcarrier k hkN l)
  have hw:=CanonicalHierarchyComponent.nonself_aestronglyMeasurable q L hkN l ε μ
    (fun j hj a=>(h1 j hj a).aestronglyMeasurable)
  have hfield:∀ᵐy ∂(volume:Measure Plane),(Scales.Gamma q L k*ε l)*μ k l y≠0→
      canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) y=
        canonicalVelocity (fun z=>(Scales.Gamma q L k*ε l)*μ k l z) y+
          HierarchyVelocitySplitting.nonself q L N k l ε μ y:=
    Filter.Eventually.of_forall (fun y _=>
      (CanonicalHierarchyComponent.canonical_total_eq_component q L hkN l ε μ h1 hTop y).2)
  have hm:=SignedProbabilityMaterial.material_bound (h1 k hkN l) (hTop k hkN l)
    (hpos k hkN l) (hmass k hkN l) (Scales.Gamma_pos q L k).le (hε l)
    hw (half_pos hell) hgap hrel' hfield
  refine ⟨hm.1,hm.2.trans ?_⟩
  exact HierarchyMaterialArithmetic.half_gap_bound hell hc hc1

end EulerLean.Patch.HierarchyMaterialSingleRate
