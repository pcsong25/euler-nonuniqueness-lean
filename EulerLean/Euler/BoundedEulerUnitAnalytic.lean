import EulerLean.Euler.BoundedEulerEvolution
import EulerLean.Euler.BoundedEulerPressureBounds
import EulerLean.Euler.FiniteEulerWeakJacobian

/-!
# Actual unit-interval analytic estimates of source Lemma 6.2

Source PDF63–64, (6.3)–(6.4). The prescribed support ball and initial
L1+Lq bound construct the genuine bounded canonical evolution. One joint
weak Jacobian has its ORIGINAL real q>2 bound; the auxiliary q=3 choice
is used only to choose its measurable representative. Its norm never
enters the displayed constants. The SAME joint pressure has its L3 bound
and the literal four real double-Riesz representation.

The velocity equation is returned as full unforced distributional
momentum, the equivalent form explicitly stated on PDF64, together with
incompressibility and that Riesz pressure. No independent bounded Leray
multiplier API, global-time extension or uniqueness theorem is asserted
by this unit analytic assembly. The constants precede all initial data
and all constructed families, pressures, Jacobians and times.
-/

noncomputable section
namespace EulerLean.Euler.BoundedEulerUnitAnalytic
open Set Filter MeasureTheory CompactLabelTransport BoundedEulerTransport
open scoped ENNReal Topology

/-- The genuine arbitrary-q physical gradient coefficient. -/
def gradientCoefficient (q : ℝ) : ℝ := RieszLpBounds.finiteConstant q

/-- A positive common bound for the three norms in (6.3). -/
def analyticBound (q M R : ℝ) : ℝ :=
  CanonicalGlobalLp.l6Bound q M (BoundedEulerSupport.supportRadius q M R) +
    gradientCoefficient q * max M 0 + BoundedEulerPressureBounds.uniformBound q M R + 1

theorem analyticBound_pos {q : ℝ} (hq : 2 < q) (M R : ℝ) :
    0 < analyticBound q M R := by
  have hg := RieszLpBounds.finiteConstant_nonneg (by linarith : 1 < q)
  have h6 := CanonicalGlobalLp.l6Bound_pos q M (BoundedEulerSupport.supportRadius q M R)
  have hP := BoundedEulerPressureBounds.uniformBound_pos q M R
  have hm : 0 ≤ gradientCoefficient q * max M 0 :=
    mul_nonneg hg (le_max_right M 0)
  unfold analyticBound
  linarith

private theorem section_norm_top {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → Plane → E} (hF : StronglyMeasurable (Function.uncurry F))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpT : p ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (F t) p volume).toReal ≤ C) :
    MemLp (fun t => (eLpNorm (F t) p volume).toReal) ⊤ (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (eLpNorm (fun t => (eLpNorm (F t) p volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤ C := by
  have hm : Measurable (fun t => (eLpNorm (F t) p volume).toReal) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT]
    have hi : Measurable (fun t => ∫⁻ x, ‖F t x‖ₑ ^ p.toReal ∂volume) :=
      (ENNReal.continuous_rpow_const.measurable.comp hF.enorm).lintegral_prod_right'
    exact (ENNReal.continuous_rpow_const.measurable.comp hi).ennreal_toReal
  have hbound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖(eLpNorm (F t) p volume).toReal‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hb t ht
  refine ⟨memLp_top_of_bound hm.aestronglyMeasurable C hbound, ?_⟩
  have he := eLpNorm_le_of_ae_bound (p := ⊤) hbound
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at he
  simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

private theorem continuous_time_clamp {F : ℝ × Plane → Plane}
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ)) :
    Continuous (fun z : ℝ × Plane => F (projIcc 0 1 zero_le_one z.1, z.2)) :=
  hc.comp_continuous
    ((continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one)).comp continuous_fst)).prodMk
      continuous_snd) (fun z => ⟨(projIcc 0 1 zero_le_one z.1).property, mem_univ _⟩)

private theorem constructed_field_time_norm_top
    {f : Plane → ℝ} (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    {R : ℝ} (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → f x = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion f h1 n R (X n))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (BoundedEulerFlow.field f R X t) 6 volume).toReal ≤ C) :
    MemLp (fun t => (eLpNorm (BoundedEulerFlow.field f R X t) 6 volume).toReal) ⊤
      (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (eLpNorm (fun t => (eLpNorm (BoundedEulerFlow.field f R X t) 6 volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤ C := by
  let F (t : ℝ) := BoundedEulerFlow.field f R X (projIcc 0 1 zero_le_one t)
  have hc : ContinuousOn (Function.uncurry (BoundedEulerFlow.field f R X))
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hs hX).2.1
  have hm : Continuous (Function.uncurry F) := continuous_time_clamp hc
  have hh := section_norm_top hm.stronglyMeasurable (by norm_num : (6 : ℝ≥0∞) ≠ 0)
    (by norm_num : (6 : ℝ≥0∞) ≠ ⊤) hC (fun t ht => by
      simpa only [F, projIcc_of_mem zero_le_one ht] using hb t ht)
  have he : (fun t => (eLpNorm (F t) 6 volume).toReal) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (fun t => (eLpNorm (BoundedEulerFlow.field f R X t) 6 volume).toReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [F, projIcc_of_mem zero_le_one ht]
  refine ⟨hh.1.ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  exact hh.2

section Constructed
variable {f : Plane → ℝ} (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
  {R : ℝ} (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → f x = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion f h1 n R (X n))
include h1 hTop hs hX

/-- ONE joint representative of the ORIGINAL weak Jacobian, for every real
q>2, with genuine time-L1 membership before its time integral is bounded. -/
theorem exists_joint_jacobian {q : ℝ} (hq : 2 < q) :
    ∃ J : ℝ → Plane → (Plane →L[ℝ] Plane),
      StronglyMeasurable (Function.uncurry J) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        CanonicalWeakGradient.IsWeakJacobian (BoundedEulerFlow.field f R X t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ≤
          gradientCoefficient q * (eLpNorm f (ENNReal.ofReal q) volume).toReal) ∧
      Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∫ t in Icc (0 : ℝ) 1, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) ≤
        gradientCoefficient q * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  obtain ⟨J, hJ, hAt, _, _⟩ :=
    FiniteEulerWeakJacobian.exists_joint_jacobian h1 hTop hs hX (by norm_num : (3 : ℝ) ≤ 3)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      CanonicalWeakGradient.IsWeakJacobian (BoundedEulerFlow.field f R X t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ≤
          gradientCoefficient q * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
    have hω1 := memLp_vorticity h1 hTop hs hX 1 t ht
    have hωq := memLp_vorticity h1 hTop hs hX (ENNReal.ofReal q) t ht
    let hω2 := SmoothL1LqApproximation.memLp_two hq hω1 hωq
    have hg := RieszLpBounds.operator_finite_bound (by linarith : 1 < q) hω2 hωq
    have he : J t =ᵐ[volume]
        (RieszGradientL2.applyFunction hω2 : Plane → (Plane →L[ℝ] Plane)) := (hAt t ht).1
    refine ⟨(hAt t ht).2.1, hg.1.ae_eq he.symm, ?_⟩
    rw [eLpNorm_congr_ae he]
    exact hg.2.trans_eq (by rw [norms h1 hTop hs hX (ENNReal.ofReal q) t ht]; rfl)
  let C := gradientCoefficient q * (eLpNorm f (ENNReal.ofReal q) volume).toReal
  have hm : AEStronglyMeasurable
      (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (FiniteEulerWeakJacobian.measurable_section_norm hJ
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < q)))
      ENNReal.ofReal_ne_top).aestronglyMeasurable
  have hi : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    apply (integrable_const C).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (hp t ht).2.2
  refine ⟨J, hJ, hp, hi, ?_⟩
  calc
    _ ≤ ∫ _t in Icc (0 : ℝ) 1, C := integral_mono_ae hi (integrable_const C) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hp t ht).2.2)
    _ = _ := by simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, C]

/-- Every-time equality identifies the SAME joint pressure with the actual
real double-Riesz sum, rather than replacing the pressure representative. -/
theorem pressure_eq_double_riesz {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm f 1 volume).toReal + (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤ M)
    {P : ℝ → Plane → ℝ}
    (hP : BoundedEulerTimeAverages.JointPoissonPressure (BoundedEulerFlow.field f R X) P)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    P t =ᵐ[volume] fun x => ∑ i : Fin 2, ∑ j : Fin 2,
      RieszGradientL2.riesz i j
        ((CanonicalL3Pressure.memLp_product_two
          (BoundedEulerTimeAverages.memLp_four_field_and_bound h1 hTop hs hX hq hM t ht).1 i j).toLp
          (CanonicalL3Pressure.product (BoundedEulerFlow.field f R X t) i j)) x := by
  have h4 := (BoundedEulerTimeAverages.memLp_four_field_and_bound h1 hTop hs hX hq hM t ht).1
  have he : P t =ᵐ[volume] CanonicalL2Pressure.pressure h4 :=
    WeakHarmonicL2.ae_eq_of_tested_laplacians_eq (hP.2.2.2 t ht).1
      (CanonicalL2Pressure.memLp_pressure h4)
      (fun ψ hψ hc => ((hP.2.2.2 t ht).2.2 ψ hψ hc).2.2.trans
        (CanonicalL2Pressure.weak_poisson h4 hψ hc).2.2.symm)
  exact he.trans (CanonicalL3Pressure.pressure_ae_sum h4)
end Constructed

/-- The actual constructed unit model has all three source norms, true
support, full unforced momentum and the SAME pressure's double-Riesz formula.
No flow, regularity, Jacobian, pressure or PDE certificate is an input. -/
theorem exists_unit_model (q M R : ℝ) (hq : 2 < q) (hM0 : 0 ≤ M) (hR : 0 ≤ R)
    (f : Plane → ℝ) (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → f x = 0)
    (hM : (eLpNorm f 1 volume).toReal + (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ (X : ℕ → ℝ → C(Labels R, Plane))
      (hX : ∀ n, RegularizedEuler.Conclusion f h1 n R (X n))
      (P : ℝ → Plane → ℝ)
      (hP : BoundedEulerTimeAverages.JointPoissonPressure (BoundedEulerFlow.field f R X) P)
      (J : ℝ → Plane → (Plane →L[ℝ] Plane)),
      BoundedEulerFlow.Conclusion f R X ∧
      Flow.ExactTransport (vorticity f R X) f (BoundedEulerFlow.forward f R X) ∧
      IsCanonicalVelocity (vorticity f R X) (BoundedEulerFlow.field f R X) ∧
      WeakEquation.IsWeakEuler (BoundedEulerFlow.field f R X) P ∧
      Theorem12EvolutionConclusions
        (BoundedEulerEvolution.evolution q (by linarith) h1 hTop hs hX
          (P := P) hP) ∧
      StronglyMeasurable (Function.uncurry J) ∧
      Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      MemLp (fun t => (eLpNorm (BoundedEulerFlow.field f R X t) 6 volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      MemLp (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      MemLp (fun t => (eLpNorm (P t) 3 volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (eLpNorm (fun t => (eLpNorm (BoundedEulerFlow.field f R X t) 6 volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1))).toReal +
      (eLpNorm (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1))).toReal +
      (eLpNorm (fun t => (eLpNorm (P t) 3 volume).toReal) ⊤
        (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤ analyticBound q M R ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∀ x, ‖BoundedEulerFlow.field f R X t x‖ ≤ BoundedEulerSupport.lqSpeed q M) ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall 0 (R + BoundedEulerSupport.lqSpeed q M) → vorticity f R X t x = 0) ∧
        MemLp (BoundedEulerFlow.field f R X t) 6 volume ∧
        CanonicalWeakGradient.IsWeakJacobian (BoundedEulerFlow.field f R X t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume ∧ MemLp (P t) 3 volume ∧
        (eLpNorm (BoundedEulerFlow.field f R X t) 6 volume).toReal +
          (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal +
          (eLpNorm (P t) 3 volume).toReal ≤ analyticBound q M R) ∧
      (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), P t =ᵐ[volume] fun x => ∑ i : Fin 2, ∑ j : Fin 2,
        RieszGradientL2.riesz i j
          ((CanonicalL3Pressure.memLp_product_two
            (BoundedEulerTimeAverages.memLp_four_field_and_bound h1 hTop hs hX hq hM t ht).1 i j).toLp
            (CanonicalL3Pressure.product (BoundedEulerFlow.field f R X t) i j)) x) := by
  obtain ⟨X, hX, hFlow, hTransport, hCanonical, hSpeed, hSupport, hSix⟩ :=
    BoundedEulerSupport.exists_supported_l6_transport hq h1 hTop hs hM
  obtain ⟨P, hP, hThree⟩ :=
    BoundedEulerPressureBounds.exists_pressure_with_uniform_bound h1 hTop hs hX hq hM
  obtain ⟨J, hJ, hGrad, hInt, _⟩ := exists_joint_jacobian h1 hTop hs hX hq
  have hinit : (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤ M :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hM
  have hcoef := RieszLpBounds.finiteConstant_nonneg (by linarith : 1 < q)
  have hSixTop := constructed_field_time_norm_top h1 hTop hs hX
    (CanonicalGlobalLp.l6Bound_pos q M (BoundedEulerSupport.supportRadius q M R)).le
    (fun t ht => (hSix t ht).2)
  have hGradTop := section_norm_top hJ
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < q))) ENNReal.ofReal_ne_top
    (mul_nonneg hcoef hM0) (fun t ht =>
      (hGrad t ht).2.2.trans (mul_le_mul_of_nonneg_left hinit hcoef))
  have hPTop := section_norm_top hP.1 (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) (BoundedEulerPressureBounds.uniformBound_pos q M R).le
    (fun t ht => (hThree t ht).2)
  refine ⟨X, hX, P, hP, J, hFlow, hTransport, hCanonical,
    BoundedEulerMomentum.weakEuler h1 hTop hs hX hP,
    BoundedEulerEvolution.theorem12Conclusions q (by linarith) h1 hTop hs hX hP,
    hJ, hInt, hSixTop.1, hGradTop.1, hPTop.1, ?_, ?_, fun t ht => pressure_eq_double_riesz h1 hTop hs hX hq hM hP t ht⟩
  · have h6 := hSixTop.2
    have hg := hGradTop.2
    change _ ≤ gradientCoefficient q * M at hg
    have hp := hPTop.2
    simp only [analyticBound, max_eq_left hM0]
    linarith
  · intro t ht
    have hg := hGrad t ht
    have hp := hThree t ht
    refine ⟨hSpeed t ht, ?_, (hSix t ht).1, hg.1, hg.2.1, hp.1, ?_⟩
    · simpa only [BoundedEulerSupport.supportRadius, max_eq_left hR] using hSupport t ht
    · have hgrad := hg.2.2.trans (mul_le_mul_of_nonneg_left hinit hcoef)
      have h6 := (hSix t ht).2
      have h3 := hp.2
      simp only [analyticBound, max_eq_left hM0]
      linarith

end EulerLean.Euler.BoundedEulerUnitAnalytic
