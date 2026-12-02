import EulerLean.Patch.SourceNormalizationFrame
import EulerLean.Foundation.LocalACScalarComposition
import EulerLean.Vortex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual transported action and source rotation

Source: (2.2), Definition4.1, and the rotation choice in the proof of
Proposition4.4, supplied PDF pp.11,28--29,34--35. The same-sign pairs
are Lean indices0,1 and2,3. Their half-axes are divided by the physical
length d; the action is the POSITIVE squared radius MINUS the negative
squared radius. The physical rotation is -1/(tau*A), so its normalized
value is exactly -1/A on the ORIGINAL affine clock.

The SAME original RLF and exact density transport derive actual centroid
AC before action AC or reciprocal differentiation. The stopped chart
condition A>=1/2 is an honest geometric input. It yields the true AE
reciprocal derivative, actual derivative integrability, and a normalized
rotation-variation bound by FOUR TIMES the ACTUAL physical action
variation. No action-variation smallness, mean ODE, phase choice,
time-infinity regularity, endpoint jet, or numerical source budget is
assumed or claimed. The positive physical horizon may contain a zero
normalized-duration prefix. The physical scale d remains positive.
-/

noncomputable section
namespace EulerLean.Patch.SourceActionRotationC0
open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped ENNReal Topology

/-- Literal source action of the actual transported first moments. -/
def action (d : ℝ) (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  Vortex.Intrinsic.A ((2*d)⁻¹ • (centers μ 0 t-centers μ 1 t))
    ((2*d)⁻¹ • (centers μ 2 t-centers μ 3 t))

/-- Physical rotation; multiplication by tau gives the source -1/A. -/
def rotation (τ d : ℝ) (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  -(τ*action d μ t)⁻¹

private theorem action_ac {T d : ℝ} {μ : Fin 4 → ℝ → Plane → ℝ}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T) :
    AbsolutelyContinuousOnInterval (action d μ) 0 T := by
  have hz := ((hb 0).sub (hb 1)).const_smul ((2*d)⁻¹)
  have hw := ((hb 2).sub (hb 3)).const_smul ((2*d)⁻¹)
  have hNz := LocalACScalarComposition.comp_contDiffOn hz isOpen_univ
    (contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun z : Plane => ‖z‖^2)).contDiffOn (fun _ _ => mem_univ _)
  have hNw := LocalACScalarComposition.comp_contDiffOn hw isOpen_univ
    (contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun z : Plane => ‖z‖^2)).contDiffOn (fun _ _ => mem_univ _)
  change AbsolutelyContinuousOnInterval (fun t =>
    Complex.normSq ((2*d)⁻¹ • (centers μ 0 t-centers μ 1 t)) -
    Complex.normSq ((2*d)⁻¹ • (centers μ 2 t-centers μ 3 t))) 0 T
  simpa only [Complex.normSq_eq_norm_sq,Function.comp_def,Pi.sub_apply] using! hNz.sub hNw

/-- Actual transport produces the rotation data; action variation remains explicit. -/
theorem rotation_data {T τ d : ℝ} (hT : 0 < T) (hτ : 0 < τ) (_hd : 0 < d)
    {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hChart : ∀ t ∈ Icc (0 : ℝ) T, (1/2 : ℝ) ≤ action d μ t) :
    AbsolutelyContinuousOnInterval (action d μ) 0 T ∧
      AbsolutelyContinuousOnInterval (rotation τ d μ) 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, τ*|rotation τ d μ t| ≤ 2) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (rotation τ d μ) (deriv (action d μ) t/(τ*(action d μ t)^2)) t ∧
        |deriv (rotation τ d μ) t| ≤ (4/τ)*|deriv (action d μ) t|) ∧
      Integrable (fun t => |deriv (action d μ) t|) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (fun t => |deriv (rotation τ d μ) t|) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T →
        (∀ s ∈ Icc (0 : ℝ) S, τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ s) =
          -(action d μ (SourceNormalizationJetsC1.time tin τ s))⁻¹ ∧
          |τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ s)| ≤ 2) ∧
        AbsolutelyContinuousOnInterval (fun s => τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ s)) 0 S ∧
        Integrable (fun s => |deriv (fun z => τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ z)) s|)
          ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
        (∫ s in 0..S,|deriv (fun z => τ*rotation τ d μ (SourceNormalizationJetsC1.time tin τ z)) s|) ≤
          4*(∫ t in tin..tin+τ*S,|deriv (action d μ) t|) := by
  have hb (i : Fin 4) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htr i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1
  have hA := action_ac (d := d) hb
  have hApos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 < action d μ t := lt_of_lt_of_le (by norm_num) (hChart t ht)
  have hRotation : AbsolutelyContinuousOnInterval (rotation τ d μ) 0 T := by
    have hφ : ContDiffOn ℝ 1 (fun z : ℝ => -(τ*z)⁻¹) (Ioi 0) := by
      intro z hz
      have hh : ContDiffAt ℝ 1 (fun w : ℝ => τ*w) z := contDiffAt_const.mul contDiffAt_id
      exact (hh.inv (mul_ne_zero hτ.ne' (ne_of_gt hz))).neg.contDiffWithinAt
    change AbsolutelyContinuousOnInterval ((fun z : ℝ => -(τ*z)⁻¹) ∘ action d μ) 0 T
    exact LocalACScalarComposition.comp_contDiffOn (E := ℝ) (γ := action d μ)
      (a := 0) (b := T) (φ := fun z : ℝ => -(τ*z)⁻¹) (U := Ioi 0)
      hA isOpen_Ioi hφ (fun t ht => hApos t (by simpa only [uIcc_of_le hT.le] using ht))
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : τ*|rotation τ d μ t| ≤ 2 := by
    have heq : rotation τ d μ t = -(τ⁻¹*(action d μ t)⁻¹) := by
      simp only [rotation,mul_inv]
    rw [heq,abs_neg,abs_mul,abs_inv,abs_of_pos hτ,abs_inv,abs_of_pos (hApos t ht),
      ←mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]
    rw [←one_div]
    apply (div_le_iff₀ (hApos t ht)).mpr
    linarith only [hChart t ht]
  have hD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (rotation τ d μ) (deriv (action d μ) t/(τ*(action d μ t)^2)) t ∧
      |deriv (rotation τ d μ) t| ≤ (4/τ)*|deriv (action d μ) t| := by
    filter_upwards [hA.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    have htC := Ioo_subset_Icc_self htm
    have ha := hApos t htC
    have hDer := ((ht (by simpa only [uIcc_of_le hT.le] using htC)).hasDerivAt.const_mul τ).inv
      (mul_ne_zero hτ.ne' ha.ne') |>.neg
    have hh : HasDerivAt (rotation τ d μ) (deriv (action d μ) t/(τ*(action d μ t)^2)) t := by
      convert hDer using 1 <;> (first | rfl | field_simp [hτ.ne',ha.ne'])
    refine ⟨hh,?_⟩
    rw [hh.deriv,abs_div,abs_of_pos (mul_pos hτ (sq_pos_of_pos ha))]
    apply (div_le_iff₀ (mul_pos hτ (sq_pos_of_pos ha))).mpr
    have hFour : 1 ≤ 4*(action d μ t)^2 := by nlinarith only [hChart t htC]
    calc
      |deriv (action d μ) t| ≤ (4*(action d μ t)^2)*|deriv (action d μ) t| :=
        le_mul_of_one_le_left (abs_nonneg _) hFour
      _ = (4/τ)*|deriv (action d μ) t| *(τ*(action d μ t)^2) := by field_simp
  have hAI : IntervalIntegrable (fun t => |deriv (action d μ) t|) volume 0 T := by
    simpa only [Real.norm_eq_abs] using hA.intervalIntegrable_deriv.norm
  have hRI : IntervalIntegrable (fun t => |deriv (rotation τ d μ) t|) volume 0 T := by
    simpa only [Real.norm_eq_abs] using hRotation.intervalIntegrable_deriv.norm
  refine ⟨hA,hRotation,hBound,hD,(intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hAI,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hRI,?_⟩
  intro tin S htin hS hEnd
  have hNorm := SourceNormalizationFrame.rotation_data hT hτ hS htin hEnd hRotation
  have hab : tin ≤ tin+τ*S := le_add_of_nonneg_right (mul_nonneg hτ.le hS)
  have hSub : uIcc tin (tin+τ*S) ⊆ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact Icc_subset_Icc htin hEnd
  have hDb : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      |deriv (rotation τ d μ) t| ≤ (4/τ)*|deriv (action d μ) t| := by
    have hh := hD.mono (fun t ht => ht.2)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hPrefixBound := intervalIntegral.integral_mono_ae_restrict hab (hRI.mono_set hSub)
    ((hAI.mono_set hSub).const_mul (4/τ))
    (hDb.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc htin hEnd) le_rfl)))
  rw [intervalIntegral.integral_const_mul] at hPrefixBound
  refine ⟨?_,hNorm.1,hNorm.2.2.1,?_⟩
  · intro s hs
    have ht : SourceNormalizationJetsC1.time tin τ s ∈ Icc (0 : ℝ) T := by
      change tin+τ*s ∈ Icc (0 : ℝ) T
      exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
    refine ⟨?_,?_⟩
    · simp only [rotation,mul_inv,mul_neg,←mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]
    · rw [abs_mul,abs_of_pos hτ]
      exact hBound _ ht
  · rw [hNorm.2.2.2]
    have hh := mul_le_mul_of_nonneg_left hPrefixBound hτ.le
    convert hh using 1 <;> (first | rfl | field_simp [hτ.ne'])

end EulerLean.Patch.SourceActionRotationC0
