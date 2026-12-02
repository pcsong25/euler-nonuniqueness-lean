import EulerLean.Imported.LeanPDE.ProductL2Sections
import EulerLean.Euler.EvolutionWeakJacobian
import EulerLean.Euler.FlowSupport

/-! Actual raw preflow joint Jacobian on the original unit slab.
The SAME original joint L2 vorticity class is reconstructed in Bochner L2
sections before the actual bounded Riesz operator and owned joint representative
are applied. Only genuine AE raw L1/Lq bounds and the original canonical identity
are inputs; no flow, transported density or strong temporal path is supplied.
The weak-Jacobian and finite-q conclusions are AE in physical time. The global
class-section representative equality asserts no canonical exceptional-time law. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.RawPreflowWeakJacobian
open Set Filter MeasureTheory RieszGradientL2 CanonicalWeakGradient
open scoped ENNReal Topology

theorem exists_joint_jacobian
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    {u : ℝ → Plane → Plane} {q M : ℝ}
    (hq : 3 ≤ q)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hslices : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      (MemLp (fun x => w (t,x)) 1 volume ∧
        (eLpNorm (fun x => w (t,x)) 1 volume).toReal ≤ M) ∧
      (MemLp (fun x => w (t,x)) (ENNReal.ofReal q) volume ∧
        (eLpNorm (fun x => w (t,x)) (ENNReal.ofReal q) volume).toReal ≤ M))
    (hcanonical : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      u t =ᵐ[volume] canonicalVelocity (fun x => w (t,x))) :
    ∃ a : Lp (Lp ℝ 2 (volume : Measure Plane)) 2
        ((volume : Measure ℝ).restrict (Icc 0 1)),
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
        (fun x => w (t,x)) =ᵐ[volume] (a t : Plane → ℝ)) ∧
      ‖a‖ = ‖w‖ ∧
      ∃ J : ℝ → Plane → (Plane →L[ℝ] Plane),
        StronglyMeasurable (Function.uncurry J) ∧
        AEStronglyMeasurable (Function.uncurry u)
          (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume) ∧
        (∀ t : ℝ, J t =ᵐ[volume]
          (RieszGradientL2.operator (a t) : Plane → (Plane →L[ℝ] Plane))) ∧
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
          IsWeakJacobian (u t) (J t) ∧
          MemLp (J t) (ENNReal.ofReal q) volume ∧
          (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ≤
            RieszLpBounds.largeQConstant * q * M) ∧
        Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
          ((volume : Measure ℝ).restrict (Icc 0 1)) ∧
        (∫ t in Icc (0 : ℝ) 1,
          (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) ≤
            RieszLpBounds.largeQConstant * q * M := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hmeasure : WeakEquation.spacetimeVolume = μ.prod (volume : Measure Plane) := by
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod, restrict_Ioo_eq_restrict_Icc]
  have hw : MemLp (fun z : ℝ × Plane => w z) 2 (μ.prod volume) := by
    rw [← hmeasure]
    exact Lp.memLp w
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨a, hsection, hanorm⟩ := hw.exists_L2_sections
  have hnorm : ‖a‖ = ‖w‖ := by
    calc
      _ = ‖hw.toLp (fun z : ℝ × Plane => w z)‖ := hanorm
      _ = (eLpNorm (fun z : ℝ × Plane => w z) 2 (μ.prod volume)).toReal := Lp.norm_toLp _ _
      _ = _ := by rw [← hmeasure]; rfl
  let g : ℝ → OperatorL2 := fun t => RieszGradientL2.operator (a t)
  have hgm : StronglyMeasurable g :=
    RieszGradientL2.operator.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable a)
  obtain ⟨V, hV, hVsection⟩ := hgm.exists_stronglyMeasurable_jointLpRepresentative
  let J (t : ℝ) (x : Plane) : Plane →L[ℝ] Plane := V (t,x)
  have hJ : StronglyMeasurable (Function.uncurry J) := hV
  have hJeq (t : ℝ) : J t =ᵐ[volume]
      (RieszGradientL2.operator (a t) : Plane → (Plane →L[ℝ] Plane)) := hVsection t
  have hproperties : ∀ᵐ t ∂μ,
      IsWeakJacobian (u t) (J t) ∧ MemLp (J t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ≤
          RieszLpBounds.largeQConstant * q * M := by
    filter_upwards [hsection, hslices, hcanonical] with t ht hs hc
    let h2 : MemLp (fun x => w (t,x)) 2 volume :=
      SmoothL1LqApproximation.memLp_two (by linarith : 2 < q) hs.1.1 hs.2.1
    have ha : a t = h2.toLp (fun x => w (t,x)) := by
      apply Lp.ext
      exact ht.symm.trans h2.coeFn_toLp.symm
    have hrep : J t =ᵐ[volume] (applyFunction h2 : Plane → (Plane →L[ℝ] Plane)) := by
      simpa only [ha, applyFunction] using hJeq t
    have hg := canonical_weak_jacobian_linear_bound hq hs.1.1 hs.2.1
    refine ⟨?_, hg.2.1.ae_eq hrep.symm, ?_⟩
    · exact FiniteEulerWeakJacobian.weakJacobian_congr_ae
        (EvolutionWeakJacobian.weakJacobian_field_congr_ae hg.1 hc.symm) hrep.symm
    · rw [eLpNorm_congr_ae hrep]
      exact hg.2.2.trans (mul_le_mul_of_nonneg_left hs.2.2
        (mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)))
  let C : ℝ := RieszLpBounds.largeQConstant * q * M
  have hm : AEStronglyMeasurable
      (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) μ :=
    (FiniteEulerWeakJacobian.measurable_section_norm hJ
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < q)))
      ENNReal.ofReal_ne_top).aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ,
      ‖(eLpNorm (J t) (ENNReal.ofReal q) volume).toReal‖ ≤ C := by
    filter_upwards [hproperties] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ht.2.2
  have hi : Integrable
      (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) μ :=
    (integrable_const C).mono' hm hb
  refine ⟨a, hsection, hnorm, J, hJ, hum.aestronglyMeasurable,
    hJeq, hproperties, hi, ?_⟩
  calc
    _ ≤ ∫ _t, C ∂μ := integral_mono_ae hi (integrable_const C)
      (hproperties.mono fun _ ht => ht.2.2)
    _ = _ := by simp only [μ, integral_const, measureReal_def,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul, C]

end EulerLean.Euler.RawPreflowWeakJacobian
