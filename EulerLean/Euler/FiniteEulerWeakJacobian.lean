import EulerLean.Euler.CanonicalWeakGradient
import EulerLean.Euler.JointPressure
import EulerLean.Euler.BoundedEulerTransport

/-!
# Actual joint weak Jacobians and common finite-q flow costs

Source PDF64-66, the genuine gradient data used in the logarithmic flow
estimate. Each actual finite Euler vorticity has its proved continuous L2
class path. Applying the genuine bounded real physical-gradient L2 operator
therefore gives a continuous operator-valued L2 class path. The audited
joint-representative construction supplies ONE jointly strongly measurable
field with EVERY-time spatial section agreement; measurable time clamping
extends it to real time.

The actual canonical weak-Jacobian theorem and actual pointwise canonical
field identity transfer through that true section agreement. Its proved
finite-q estimate and exact MP norm conservation give every-time genuine
Lq membership and the bound largeQConstant*q*initialLq. The joint raw
lintegral formula proves measurability of the ACTUAL section norm cost;
its bounded domination proves genuine time-L1 membership and the integral
bound. No integrability is inferred from a totalized integral value.

The family wrapper supplies the joint Jacobians, actual field measurability,
weak derivatives and common q*M time costs from the actual finite Euler
data. There is no uniform vorticity-infinity dependence in these numerical
bounds, and no assigned Jacobian, desired regularity or time-cost oracle.
Flow convergence still requires its actual drift convergence/flow data.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerWeakJacobian
open Set Filter MeasureTheory RieszGradientL2 CanonicalWeakGradient BoundedEulerTransport
open scoped ENNReal Topology

abbrev Time := Icc (0 : ℝ) 1
abbrev Jacobian := Plane →L[ℝ] Plane

/-- The genuine finite-p section seminorm of a joint representative is measurable.
No section finiteness is inferred from the totalized real norm. -/
theorem measurable_section_norm {J : ℝ × Plane → Jacobian} (hJ : StronglyMeasurable J)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpT : p ≠ ⊤) :
    Measurable (fun t => (eLpNorm (fun x => J (t, x)) p volume).toReal) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT]
  have hi : Measurable (fun t => ∫⁻ x, ‖J (t, x)‖ₑ ^ p.toReal ∂volume) :=
    (ENNReal.continuous_rpow_const.measurable.comp hJ.enorm).lintegral_prod_right'
  exact (ENNReal.continuous_rpow_const.measurable.comp hi).ennreal_toReal

/-- Changing a genuine weak Jacobian on a spatial null set preserves every
actual compact tested integral and its identity. -/
theorem weakJacobian_congr_ae {u : Plane → Plane} {J K : Plane → Jacobian}
    (h : IsWeakJacobian u J) (heq : J =ᵐ[volume] K) : IsWeakJacobian u K := by
  intro ψ hψ hcψ v
  have ht := h ψ hψ hcψ v
  have hi : (fun x => ψ x • K x v) =ᵐ[volume] fun x => ψ x • J x v := by
    filter_upwards [heq] with x hx
    rw [hx]
  exact ⟨ht.1.congr hi.symm, ht.2.1, (integral_congr_ae hi).trans ht.2.2⟩

section OneFamily
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
  {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
  (hX : ∀ k, RegularizedEuler.Conclusion w₀ h1 k R (X k))

/-- The actual bounded L2 gradient operator acts on the genuine continuous
transported-vorticity L2 classes. -/
def jacobianClass (t : Time) : OperatorL2 :=
  operator (((BoundedEulerTransport.strongLp h1 hTop hs hX 2 (by norm_num) (by norm_num)).memLp t t.2).toLp
    (vorticity w₀ R X t))

theorem continuous_jacobianClass : Continuous (jacobianClass h1 hTop hs hX) :=
  operator.continuous.comp (BoundedEulerTransport.strongLp h1 hTop hs hX 2 (by norm_num) (by norm_num)).continuous

/-- ONE genuine jointly strongly measurable field, with EVERY-time spatial
agreement with the actual L2 gradient class and genuine all-time Lq bounds. -/
theorem exists_joint_jacobian {q : ℝ} (hq : 3 ≤ q) :
    ∃ J : ℝ → Plane → Jacobian, StronglyMeasurable (Function.uncurry J) ∧
      (∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1,
        (J t =ᵐ[volume] (jacobianClass h1 hTop hs hX ⟨t, ht⟩ : Plane → Jacobian)) ∧
        IsWeakJacobian (BoundedEulerFlow.field w₀ R X t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ≤
          RieszLpBounds.largeQConstant * q * (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal) ∧
      Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∫ t in Icc (0 : ℝ) 1, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) ≤
        RieszLpBounds.largeQConstant * q * (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal := by
  obtain ⟨U, hU, hsection⟩ := (continuous_jacobianClass h1 hTop hs hX).stronglyMeasurable
    |>.exists_stronglyMeasurable_jointLpRepresentative
  let J (t : ℝ) (x : Plane) : Jacobian := U (projIcc 0 1 zero_le_one t, x)
  have hJ : StronglyMeasurable (Function.uncurry J) :=
    hU.comp_measurable (((continuous_projIcc (h := zero_le_one)).measurable.comp measurable_fst).prodMk measurable_snd)
  have hJeq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      J t =ᵐ[volume] (jacobianClass h1 hTop hs hX ⟨t, ht⟩ : Plane → Jacobian) := by
    simpa only [J, projIcc_of_mem zero_le_one ht] using hsection ⟨t, ht⟩
  have hproperties (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsWeakJacobian (BoundedEulerFlow.field w₀ R X t) (J t) ∧
      MemLp (J t) (ENNReal.ofReal q) volume ∧
      (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ≤
        RieszLpBounds.largeQConstant * q * (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal := by
    have hω1 := memLp_vorticity h1 hTop hs hX 1 t ht
    have hωq := memLp_vorticity h1 hTop hs hX (ENNReal.ofReal q) t ht
    have hg := canonical_weak_jacobian_linear_bound hq hω1 hωq
    have hrep : J t =ᵐ[volume] (applyFunction (SmoothL1LqApproximation.memLp_two (by linarith) hω1 hωq)
        : Plane → Jacobian) := hJeq t ht
    have hfield : BoundedEulerFlow.field w₀ R X t = canonicalVelocity (vorticity w₀ R X t) :=
      funext (field_eq_canonicalVelocity h1 hTop hs hX t ht)
    refine ⟨?_, hg.2.1.ae_eq hrep.symm, ?_⟩
    · rw [hfield]
      exact weakJacobian_congr_ae hg.1 hrep.symm
    · rw [eLpNorm_congr_ae hrep]
      exact hg.2.2.trans_eq (by rw [norms h1 hTop hs hX (ENNReal.ofReal q) t ht])
  let C := RieszLpBounds.largeQConstant * q * (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)) ENNReal.toReal_nonneg
  have hm : AEStronglyMeasurable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (measurable_section_norm hJ (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < q))) ENNReal.ofReal_ne_top).aestronglyMeasurable
  have hb : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖(eLpNorm (J t) (ENNReal.ofReal q) volume).toReal‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (hproperties t ht).2.2
  have hi : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      (volume.restrict (Icc (0 : ℝ) 1)) := (integrable_const C).mono' hm hb
  refine ⟨J, hJ, fun t ht => ⟨hJeq t ht, hproperties t ht⟩, hi, ?_⟩
  calc
    _ ≤ ∫ _t in Icc (0 : ℝ) 1, C := integral_mono_ae hi (integrable_const C) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hproperties t ht).2.2)
    _ = _ := by simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, C]

include h1 hTop hs hX in
theorem field_aestronglyMeasurable_closed :
    AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod volume) := by
  have hm := velocity_measurable h1 hTop hs hX
  rwa [Flow.spacetimeVolume_eq_restrictedTime_prod, restrict_Ioo_eq_restrict_Icc] at hm

end OneFamily

/-- Actual finite Euler data supply the joint Jacobians and every weak-Jacobian,
Lq and time-cost premise of the logarithmic flow estimates. The numerical
bound depends only on q and the common initial L1+Lq bound M. -/
theorem exists_family {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal +
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ J : ℕ → ℝ → Plane → Jacobian, (∀ n, StronglyMeasurable (Function.uncurry (J n))) ∧
      (∀ n, AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field (w₀ n) R (X n)))
        (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod volume)) ∧
      (∀ n t, t ∈ Icc (0 : ℝ) 1 →
        IsWeakJacobian (BoundedEulerFlow.field (w₀ n) R (X n) t) (J n t) ∧
        MemLp (J n t) (ENNReal.ofReal q) volume ∧
        (eLpNorm (J n t) (ENNReal.ofReal q) volume).toReal ≤ RieszLpBounds.largeQConstant * q * M) ∧
      (∀ n, Integrable (fun t => (eLpNorm (J n t) (ENNReal.ofReal q) volume).toReal)
        (volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ n, (∫ t in Icc (0 : ℝ) 1, (eLpNorm (J n t) (ENNReal.ofReal q) volume).toReal) ≤
        RieszLpBounds.largeQConstant * q * M := by
  have hex (n : ℕ) := exists_joint_jacobian (h1 n) (hTop n) (hs n) (hX n) hq
  choose J hm hp hi hb using hex
  have hcoef : 0 ≤ RieszLpBounds.largeQConstant * q :=
    mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith)
  have hqM (n : ℕ) : (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hM n)
  refine ⟨J, hm, fun n => field_aestronglyMeasurable_closed (h1 n) (hTop n) (hs n) (hX n),
    fun n t ht => ⟨(hp n t ht).2.1, (hp n t ht).2.2.1, ?_⟩, hi, fun n => ?_⟩
  · exact (hp n t ht).2.2.2.trans (mul_le_mul_of_nonneg_left (hqM n) hcoef)
  · exact (hb n).trans (mul_le_mul_of_nonneg_left (hqM n) hcoef)

end EulerLean.Euler.FiniteEulerWeakJacobian
