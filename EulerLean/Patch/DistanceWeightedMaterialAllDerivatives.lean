import EulerLean.Patch.DistanceWeightedMaterialRate
import EulerLean.Patch.ExteriorMaterialAllDerivatives

/-!
# Actual Cauchy estimates retaining the exterior distance factor

Source PDF p.32, same-index companion ingredient of (4.5).
The literal material integral has a genuine reciprocal-cube holomorphic
representation. A finite active-source radius is used ONLY to establish
weighted L1 and that representation; it is absent from every bound.
On the receiving Cauchy ball the nonself difference B+A*|x-y| retains its
one distance, giving 16*B*TV/d^3+16*A*TV/d^2+48*TV^2/d^4.
Primary Cauchy calculus then bounds every actual real spatial derivative
by m! times that expression divided by (d/4)^m.

The direction is constant in SPACE. No derivative or analytic certificate
is supplied. The probability corollary derives signed total variation
Gamma before substitution. The active source geometry and nonself
relative estimate remain honest generic intermediate inputs. This is
not a companion geometry producer, time derivative or full (4.5).
-/

noncomputable section
namespace EulerLean.Patch.DistanceWeightedMaterialAllDerivatives
open Set Filter MeasureTheory Euler ExteriorMaterialAnalytic Metric
open scoped Topology

theorem all_orders {ω : Plane → ℝ} {v : Plane} {u w : Plane → Plane} {d B A R : ℝ} {x : Plane}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume) (hw : AEStronglyMeasurable w volume) (hd : 0 < d)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hSource : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖x-y‖ ≤ R)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖v-w y‖ ≤ B+A*‖x-y‖)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → u y=canonicalVelocity ω y+w y) (n : ℕ) :
    Integrable (ExteriorMaterialRate.materialDensity ω x v u) volume ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (field ω v u) x ∧
      ‖iteratedFDeriv ℝ n (field ω v u) x‖ ≤
        (n.factorial : ℝ)*(16*B*(∫ y, ‖ω y‖)/d^3+16*A*(∫ y, ‖ω y‖)/d^2+
          48*(∫ y, ‖ω y‖)^2/d^4)/(d/4)^n := by
  have hCap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖v-w y‖ ≤ B+A*R := by
    filter_upwards [hrel,hSource] with y hy hs hn
    exact (hy hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs hn) hA))
  have hh := holomorphic_representation h1 hTop hw hd hgap hCap hfield
  have hNearBound (z : Plane) (hz : z ∈ Metric.ball x (d/2)) :
      ‖coefficient ω v u z‖ ≤ 16*B*(∫ y, ‖ω y‖)/d^3+
        16*A*(∫ y, ‖ω y‖)/d^2+48*(∫ y, ‖ω y‖)^2/d^4 := by
    have hz' : ‖x-z‖ < d/2 := by
      simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    have hNear : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d/2 ≤ ‖z-y‖ := by
      filter_upwards [hgap] with y hy hn
      linarith [norm_sub_le_norm_sub_add_norm_sub x z y,hy hn]
    have hRel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖v-w y‖ ≤ B+(2*A)*‖z-y‖ := by
      filter_upwards [hrel,hNear] with y hy hn hnz
      have hr : ‖x-y‖ ≤ 2*‖z-y‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub x z y,hn hnz]
      calc
        _ ≤ B+A*(2*‖z-y‖) := (hy hnz).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hA))
        _ = B+(2*A)*‖z-y‖ := by ring
    have hMat := DistanceWeightedMaterialRate.material_split_bound h1 hTop hw (half_pos hd)
      hB (by positivity : 0 ≤ 2*A) hNear hRel hfield
    rw [←norm_conjugateOperator_apply,(hh.2 z hz).2.1.symm]
    exact hMat.2.2.trans_eq (by field_simp;ring)
  let F := coefficient ω v u
  have hself : x ∈ Metric.ball x (d/2) := Metric.mem_ball_self (half_pos hd)
  have hFc : ContDiffAt ℂ (⊤ : ℕ∞) F x := (hh.1 x hself).contDiffAt
  have hFR : ContDiffAt ℝ (⊤ : ℕ∞) F x := hFc.restrict_scalars ℝ
  have hFn : ContDiffAt ℂ (n : ℕ∞) F x :=
    hFc.of_le (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))
  have hNorm : ‖iteratedFDeriv ℝ n F x‖=‖iteratedDeriv n F x‖ := by
    calc
      _ = ‖iteratedFDeriv ℂ n F x‖ := by
        rw [←hFn.restrictScalars_iteratedFDeriv (𝕜 := ℝ),Function.comp_apply,
          ContinuousMultilinearMap.norm_restrictScalars]
      _ = _ := norm_iteratedFDeriv_eq_norm_iteratedDeriv
  have hBall : Metric.closedBall x (d/4) ⊆ Metric.ball x (d/2) := by
    intro z hz
    have hh := Metric.mem_closedBall.mp hz
    change dist z x < d/2
    linarith
  have hDiff : DiffContOnCl ℂ F (Metric.ball x (d/4)) :=
    (hh.1.differentiableOn.mono (closure_ball_subset_closedBall.trans hBall)).diffContOnCl
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity : 0 < d/4) hDiff
    (fun z hz => hNearBound z (hBall (Metric.sphere_subset_closedBall hz)))
  have hEq : field ω v u =ᶠ[𝓝 x] conjugateOperator ∘ F := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with z hz
    exact (hh.2 z hz).2.1
  have hSmooth : ContDiffAt ℝ (⊤ : ℕ∞) (field ω v u) x :=
    (conjugateOperator.contDiff.contDiffAt.comp x hFR).congr_of_eventuallyEq hEq
  have hL : ‖conjugateOperator‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [norm_conjugateOperator_apply,one_mul]
  have hBound := conjugateOperator.norm_iteratedFDeriv_comp_left hFR
    (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))
  refine ⟨(hh.2 x hself).1,hSmooth,?_⟩
  calc
    _ = ‖iteratedFDeriv ℝ n (conjugateOperator ∘ F) x‖ :=
      congrArg norm ((hEq.iteratedFDeriv ℝ n).eq_of_nhds)
    _ ≤ ‖conjugateOperator‖*‖iteratedFDeriv ℝ n F x‖ := hBound
    _ ≤ 1*‖iteratedFDeriv ℝ n F x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖iteratedDeriv n F x‖ := by rw [one_mul,hNorm]
    _ ≤ _ := hC

theorem signed_probability_all_orders {μ : Plane → ℝ} {v : Plane} {u w : Plane → Plane}
    (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ y) (hmass : (∫ y : Plane, μ y)=1)
    {Γ ε d B A R : ℝ} (hΓ : 0 ≤ Γ) (hε : |ε|=1) (hw : AEStronglyMeasurable w volume)
    {x : Plane} (hd : 0 < d) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hSource : ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → ‖x-y‖ ≤ R)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → ‖v-w y‖ ≤ B+A*‖x-y‖)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), (Γ*ε)*μ y ≠ 0 →
      u y=canonicalVelocity (fun z => (Γ*ε)*μ z) y+w y) (n : ℕ) :
    Integrable (ExteriorMaterialRate.materialDensity (fun y => (Γ*ε)*μ y) x v u) volume ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (field (fun y => (Γ*ε)*μ y) v u) x ∧
      ‖iteratedFDeriv ℝ n (field (fun y => (Γ*ε)*μ y) v u) x‖ ≤
        (n.factorial : ℝ)*(16*B*Γ/d^3+16*A*Γ/d^2+48*Γ^2/d^4)/(d/4)^n := by
  have hsgap : ∀ᵐ y ∂(volume : Measure Plane), (Γ*ε)*μ y ≠ 0 → d ≤ ‖x-y‖ :=
    hgap.mono (fun y hy hn => hy (right_ne_zero_of_mul hn))
  have hsSource : ∀ᵐ y ∂(volume : Measure Plane), (Γ*ε)*μ y ≠ 0 → ‖x-y‖ ≤ R :=
    hSource.mono (fun y hy hn => hy (right_ne_zero_of_mul hn))
  have hsrel : ∀ᵐ y ∂(volume : Measure Plane), (Γ*ε)*μ y ≠ 0 → ‖v-w y‖ ≤ B+A*‖x-y‖ :=
    hrel.mono (fun y hy hn => hy (right_ne_zero_of_mul hn))
  have hh := all_orders (h1.const_mul (Γ*ε)) (hTop.const_mul (Γ*ε)) hw hd hB hA hsSource hsgap hsrel hfield n
  have hm := (SignedProbabilityMaterial.norm_mass (memLp_one_iff_integrable.mp h1) hpos hmass hΓ hε).2
  refine ⟨hh.1,hh.2.1,?_⟩
  simpa only [hm] using hh.2.2

end EulerLean.Patch.DistanceWeightedMaterialAllDerivatives
