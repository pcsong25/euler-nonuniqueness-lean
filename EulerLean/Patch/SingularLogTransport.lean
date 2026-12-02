import EulerLean.Patch.RegularizedLogEulerian
import EulerLean.Patch.LogRegularizationLimit

/-!
# Singular logarithmic transport from actual fixed-trajectory domination

The parameter limit keeps the actual time-label trajectories fixed. True
L1/L-infinity transport invariants and pair measure preservation prove an
absolute singular-kernel majorant on that fixed product measure. There is
no domination assertion with a moving observation pole.
-/

noncomputable section

namespace EulerLean.Patch.SingularLogTransport

open Set Filter MeasureTheory Measure Euler LogPotentialGradient TransportMoment
open RegularizedLogTransport UniformAdaptedBounds
open scoped ENNReal Topology

def interactionBound (w : Plane → ℝ) : ℝ :=
  2 * Real.pi * (eLpNorm w ⊤ volume).toReal * (eLpNorm w 1 volume).toReal +
    (eLpNorm w 1 volume).toReal ^ 2

def labelInteraction (X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ)
    (p : ℝ × (Plane × Plane)) : Plane :=
  (ω₀ p.2.1 * ω₀ p.2.2) •
    kernel (extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2)

def labelDensity (u X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ)
    (p : ℝ × (Plane × Plane)) : ℝ :=
  kernelToDual (labelInteraction X ω₀ p)
    (u p.1 (extendedFlow X p.1 p.2.1) - u p.1 (extendedFlow X p.1 p.2.2))

def labelRate (u X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ q : Plane × Plane, labelDensity u X ω₀ (t, q) ∂pairVolume

/-- The positive logarithmic pair integral, the negative of the source's
signed self-energy convention. -/
def energy (ω : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  -LogEnergyIntegrability.selfEnergy (ω t)

/-- The genuine near/far interaction estimate, before any time limit. -/
theorem integral_norm_interactionDensity_le {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) :
    (∫ q : Plane × Plane, ‖KernelMoment.interactionDensity w w q‖ ∂pairVolume) ≤
      interactionBound w := by
  let N : Plane → Plane := (Metric.ball (0 : Plane) 1).indicator kernel
  let C := (eLpNorm w ⊤ volume).toReal
  have hw := memLp_one_iff_integrable.mp h1
  have hN : Integrable N volume :=
    (integrableOn_kernel_ball 1).integrable_indicator Metric.isOpen_ball.measurableSet
  have hprod := hN.norm.mul_prod hw.norm
  have hshear := measurePreserving_sub_prod (volume : Measure Plane) (volume : Measure Plane)
  have hnear : Integrable (fun q : Plane × Plane => C * (‖N (q.1 - q.2)‖ * ‖w q.2‖))
      pairVolume := (hshear.integrable_comp_of_integrable hprod).const_mul C
  have hfar : Integrable (fun q : Plane × Plane => ‖w q.1‖ * ‖w q.2‖) pairVolume :=
    hw.norm.mul_prod hw.norm
  have hpoint : ∀ᵐ q ∂pairVolume, ‖KernelMoment.interactionDensity w w q‖ ≤
      C * (‖N (q.1 - q.2)‖ * ‖w q.2‖) + ‖w q.1‖ * ‖w q.2‖ := by
    filter_upwards [quasiMeasurePreserving_fst.ae (norm_ae_le_eLpNorm_top_toReal hTop)] with q hq
    rw [KernelMoment.interactionDensity, norm_smul, norm_mul]
    by_cases hin : q.1 - q.2 ∈ Metric.ball (0 : Plane) 1
    · have hn : N (q.1 - q.2) = kernel (q.1 - q.2) := indicator_of_mem hin kernel
      rw [hn]
      calc
        _ ≤ C * (‖kernel (q.1 - q.2)‖ * ‖w q.2‖) := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_right hq (mul_nonneg (norm_nonneg (w q.2)) (norm_nonneg (kernel (q.1 - q.2))))
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hn : N (q.1 - q.2) = 0 := indicator_of_notMem hin kernel
      have hk : ‖kernel (q.1 - q.2)‖ ≤ 1 := norm_kernel_le_one_of_one_le
        (le_of_not_gt (fun h => hin (by simpa only [Metric.mem_ball, dist_zero_right] using h)))
      rw [hn, norm_zero, zero_mul, mul_zero, zero_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hk
        (mul_nonneg (norm_nonneg (w q.1)) (norm_nonneg (w q.2)))
  have heq : (∫ q : Plane × Plane, ‖N (q.1 - q.2)‖ * ‖w q.2‖ ∂pairVolume) =
      (∫ z : Plane, ‖N z‖) * ∫ y : Plane, ‖w y‖ := by
    exact (integral_comp_measurePreserving hshear hprod.aestronglyMeasurable).trans
      (integral_prod_mul (fun z : Plane => ‖N z‖) (fun y : Plane => ‖w y‖))
  have hNI : (∫ z : Plane, ‖N z‖) = 2 * Real.pi := by
    simpa only [N, norm_indicator_eq_indicator_norm, integral_indicator Metric.isOpen_ball.measurableSet,
      mul_one] using (integral_norm_kernel_ball (by norm_num : (0 : ℝ) < 1)).2
  have hb := integral_mono_ae (KernelMoment.integrable_interactionDensity h1 hTop h1).norm
    (hnear.add hfar) hpoint
  dsimp only [Pi.add_apply] at hb
  have hfarI : (∫ q : Plane × Plane, ‖w q.1‖ * ‖w q.2‖ ∂pairVolume) =
      (∫ x : Plane, ‖w x‖) ^ 2 := by
    simpa only [pow_two] using integral_prod_mul (fun x : Plane => ‖w x‖) (fun x : Plane => ‖w x‖)
  rw [integral_add hnear hfar, integral_const_mul, heq, hNI,
    hfarI, integral_norm_vorticity_eq_eLpNorm_one_toReal h1] at hb
  simpa only [interactionBound, C, pow_two, mul_assoc, mul_left_comm, mul_comm] using hb

theorem aestronglyMeasurable_labelInteraction {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (h1 : MemLp ω₀ 1 volume) :
    AEStronglyMeasurable (labelInteraction X ω₀) (timeMeasure.prod pairVolume) := by
  have hpa : Measurable (fun p : ℝ × (Plane × Plane) => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpb : Measurable (fun p : ℝ × (Plane × Plane) => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hx := (measurable_extendedFlow hflow).comp hpa
  have hy := (measurable_extendedFlow hflow).comp hpb
  have hw : AEStronglyMeasurable (fun q : Plane × Plane => ω₀ q.1 * ω₀ q.2) pairVolume :=
    h1.aestronglyMeasurable.comp_fst.mul h1.aestronglyMeasurable.comp_snd
  exact hw.comp_snd.smul (measurable_kernel.comp (hx.sub hy)).aestronglyMeasurable

/-- Actual pair MP and exact transport transfer the absolute singular
interaction at each physical time, with conserved genuine finite norms. -/
theorem labelInteraction_slice {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun q : Plane × Plane => labelInteraction X ω₀ (t, q)) pairVolume ∧
      (∫ q : Plane × Plane, ‖labelInteraction X ω₀ (t, q)‖ ∂pairVolume) ≤ interactionBound ω₀ := by
  have hw := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht
  have hwt := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hTop t ht
  have hi := KernelMoment.integrable_interactionDensity hw.1 hwt.1 hw.1
  have hm := (hflow.inverse_at t ht).measurePreserving
  have hmp := hm.prod hm
  have heq : (fun q : Plane × Plane => KernelMoment.interactionDensity (ω t) (ω t)
      (X t q.1, X t q.2)) =ᵐ[pairVolume]
      (fun q => labelInteraction X ω₀ (t, q)) := by
    filter_upwards [quasiMeasurePreserving_fst.ae (htransport t ht),
      quasiMeasurePreserving_snd.ae (htransport t ht)] with q hqa hqb
    simp only [KernelMoment.interactionDensity, labelInteraction, extendedFlow_eq X ht, hqa, hqb]
  refine ⟨(hmp.integrable_comp_of_integrable hi).congr heq, ?_⟩
  calc
    _ = ∫ q : Plane × Plane, ‖KernelMoment.interactionDensity (ω t) (ω t)
        (X t q.1, X t q.2)‖ ∂pairVolume := integral_congr_ae (heq.fun_comp norm).symm
    _ = ∫ q : Plane × Plane, ‖KernelMoment.interactionDensity (ω t) (ω t) q‖ ∂pairVolume :=
      integral_comp_measurePreserving hmp hi.norm.aestronglyMeasurable
    _ ≤ interactionBound (ω t) := integral_norm_interactionDensity_le hw.1 hwt.1
    _ = _ := by simp only [interactionBound, hw.2, hwt.2]

/-- Genuine singular time/product integrability follows from the actual
uniform transported L1/L-infinity estimate, not a supplied majorant. -/
theorem integrable_labelInteraction {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) :
    Integrable (labelInteraction X ω₀) (timeMeasure.prod pairVolume) := by
  have hm := aestronglyMeasurable_labelInteraction hflow h1
  apply (integrable_prod_iff hm).mpr
  refine ⟨?_, (integrable_const (interactionBound ω₀) : Integrable (fun _ : ℝ => interactionBound ω₀)
    timeMeasure).mono' hm.norm.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (labelInteraction_slice hflow htransport h1 hTop ht).1
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (labelInteraction_slice hflow htransport h1 hTop ht).2

theorem aestronglyMeasurable_labelDensity {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω₀ : Plane → ℝ} (h1 : MemLp ω₀ 1 volume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume) :
    AEStronglyMeasurable (labelDensity u X ω₀) (timeMeasure.prod pairVolume) := by
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  have hv := hu'.comp_quasiMeasurePreserving (extendedFlow_measurePreserving hflow).quasiMeasurePreserving
  have hpa : Measure.QuasiMeasurePreserving
      (fun p : ℝ × (Plane × Plane) => (p.1, p.2.1))
      (timeMeasure.prod pairVolume) (timeMeasure.prod (volume : Measure Plane)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (MeasurePreserving.id timeMeasure).quasiMeasurePreserving quasiMeasurePreserving_fst
  have hpb : Measure.QuasiMeasurePreserving
      (fun p : ℝ × (Plane × Plane) => (p.1, p.2.2))
      (timeMeasure.prod pairVolume) (timeMeasure.prod (volume : Measure Plane)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (MeasurePreserving.id timeMeasure).quasiMeasurePreserving quasiMeasurePreserving_snd
  have hV := (hv.comp_quasiMeasurePreserving hpa).sub (hv.comp_quasiMeasurePreserving hpb)
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((kernelToDual.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_labelInteraction hflow h1)).prodMk hV)

theorem norm_labelDensity_le {u X : ℝ → Plane → Plane} {ω₀ : Plane → ℝ}
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {p : ℝ × (Plane × Plane)} (ht : p.1 ∈ Icc (0 : ℝ) 1) :
    ‖labelDensity u X ω₀ p‖ ≤ (2 * U) * ‖labelInteraction X ω₀ p‖ := by
  have hva := hspeed p.1 ht (extendedFlow X p.1 p.2.1)
  have hvb := hspeed p.1 ht (extendedFlow X p.1 p.2.2)
  have hv : ‖u p.1 (extendedFlow X p.1 p.2.1) - u p.1 (extendedFlow X p.1 p.2.2)‖ ≤ 2 * U :=
    (norm_sub_le _ _).trans (by linarith)
  exact ((kernelToDual (labelInteraction X ω₀ p)).le_opNorm _).trans
    (by rw [kernelToDual.norm_map]; exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem integrable_labelDensity {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (labelDensity u X ω₀) (timeMeasure.prod pairVolume) := by
  apply ((integrable_labelInteraction hflow htransport h1 hTop).norm.const_mul (2 * U)).mono'
    (aestronglyMeasurable_labelDensity hflow h1 hu)
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p ht
  exact norm_labelDensity_le hspeed ht

/-- The smooth kernel converges even at its actual zero-extended pole. -/
theorem tendsto_regularizedKernel {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (z : Plane) :
    Tendsto (fun n => LogKernelRegularization.regularizedKernel (ε n) z) atTop (𝓝 (kernel z)) := by
  by_cases hz : z = 0
  · simpa only [hz, LogKernelRegularization.regularizedKernel_zero, kernel_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Plane)) atTop (𝓝 0))
  have hp : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have ht : Tendsto (fun n => (‖z‖ ^ 2 + ε n ^ 2)⁻¹) atTop (𝓝 ((‖z‖ ^ 2)⁻¹)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds.add (hε.pow 2)).inv₀ (by simpa using hp)
  simpa only [LogKernelRegularization.regularizedKernel, kernel, normSq_eq_norm_sq] using
    ht.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => perp z) atTop (𝓝 (perp z)))

theorem tendsto_labelRateDensity {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (u X : ℝ → Plane → Plane) (ω₀ : Plane → ℝ) (p : ℝ × (Plane × Plane)) :
    Tendsto (fun n => RegularizedLogTransport.labelRateDensity (ε n) u X ω₀ p)
      atTop (𝓝 (labelDensity u X ω₀ p)) := by
  let z := extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2
  let v := u p.1 (extendedFlow X p.1 p.2.1) - u p.1 (extendedFlow X p.1 p.2.2)
  let L := (ContinuousLinearMap.apply ℝ ℝ v).comp kernelToDual.toContinuousLinearMap
  have ht := L.continuous.continuousAt.tendsto.comp
    ((tendsto_regularizedKernel hε z).const_smul (ω₀ p.2.1 * ω₀ p.2.2))
  change Tendsto (fun n => L ((ω₀ p.2.1 * ω₀ p.2.2) •
    LogKernelRegularization.regularizedKernel (ε n) z)) atTop (𝓝 (labelDensity u X ω₀ p)) at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by
    change kernelToDual ((ω₀ p.2.1 * ω₀ p.2.2) •
      LogKernelRegularization.regularizedKernel (ε n) z) v =
        (ω₀ p.2.1 * ω₀ p.2.2) * regularizedDifferential (ε n) z v
    rw [map_smul, kernelToDual_regularizedKernel]
    rfl

/-- A stationary singular majorant on the fixed time-label product
dominates every positive regularization. -/
theorem norm_regularized_labelRateDensity_le {ε : ℝ} (hε : 0 < ε)
    {u X : ℝ → Plane → Plane} {ω₀ : Plane → ℝ} {U : ℝ}
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {p : ℝ × (Plane × Plane)} (ht : p.1 ∈ Icc (0 : ℝ) 1) :
    ‖RegularizedLogTransport.labelRateDensity ε u X ω₀ p‖ ≤
      (2 * U) * ‖labelInteraction X ω₀ p‖ := by
  have hva := hspeed p.1 ht (extendedFlow X p.1 p.2.1)
  have hvb := hspeed p.1 ht (extendedFlow X p.1 p.2.2)
  have hv : ‖u p.1 (extendedFlow X p.1 p.2.1) - u p.1 (extendedFlow X p.1 p.2.2)‖ ≤ 2 * U :=
    (norm_sub_le _ _).trans (by linarith)
  have hd : ‖regularizedDifferential ε
      (extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2)‖ ≤
      ‖kernel (extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2)‖ := by
    rw [← kernelToDual_regularizedKernel, kernelToDual.norm_map]
    exact LogKernelRegularization.norm_regularizedKernel_le_kernel hε _
  rw [RegularizedLogTransport.labelRateDensity, norm_mul, labelInteraction, norm_smul]
  have hb := ((regularizedDifferential ε
    (extendedFlow X p.1 p.2.1 - extendedFlow X p.1 p.2.2)).le_opNorm _).trans
      (mul_le_mul hd hv (norm_nonneg _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)

/-- Genuine dominated convergence on the fixed actual time-label space
gives convergence of each actual time primitive. -/
theorem tendsto_integral_labelRate {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∫ s in 0..t, RegularizedLogTransport.labelRate (ε n) u X ω₀ s)
      atTop (𝓝 (∫ s in 0..t, labelRate u X ω₀ s)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 t)
  have hμ : μ ≤ timeMeasure := Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
  have hr n : Integrable (RegularizedLogTransport.labelRateDensity (ε n) u X ω₀)
      (μ.prod pairVolume) :=
    (RegularizedLogTransport.integrable_labelRateDensity (hεpos n) hflow
      (memLp_one_iff_integrable.mp h1) hu hspeed).mono_measure (Measure.prod_mono hμ le_rfl)
  have hs : Integrable (labelDensity u X ω₀) (μ.prod pairVolume) :=
    (integrable_labelDensity hflow htransport h1 hTop hu hspeed).mono_measure (Measure.prod_mono hμ le_rfl)
  have hm : Integrable (fun p => (2 * U) * ‖labelInteraction X ω₀ p‖) (μ.prod pairVolume) :=
    ((integrable_labelInteraction hflow htransport h1 hTop).norm.const_mul (2 * U)).mono_measure
      (Measure.prod_mono hμ le_rfl)
  have hlim : Tendsto (fun n => ∫ p : ℝ × (Plane × Plane),
      RegularizedLogTransport.labelRateDensity (ε n) u X ω₀ p ∂(μ.prod pairVolume)) atTop
      (𝓝 (∫ p : ℝ × (Plane × Plane), labelDensity u X ω₀ p ∂(μ.prod pairVolume))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => (2 * U) * ‖labelInteraction X ω₀ p‖)
    · exact Eventually.of_forall fun n => (hr n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => by
        filter_upwards [quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with p hp
        exact norm_regularized_labelRateDensity_le (hεpos n) hspeed ⟨hp.1, hp.2.trans ht.2⟩
    · exact hm
    · exact Eventually.of_forall (tendsto_labelRateDensity hε u X ω₀)
  have hreg n : (∫ s in 0..t, RegularizedLogTransport.labelRate (ε n) u X ω₀ s) =
      ∫ p : ℝ × (Plane × Plane), RegularizedLogTransport.labelRateDensity (ε n) u X ω₀ p ∂(μ.prod pairVolume) := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    rw [integral_prod _ (hr n)]
    change _ = ∫ s in Icc 0 t, ∫ q : Plane × Plane,
      RegularizedLogTransport.labelRateDensity (ε n) u X ω₀ (s, q) ∂pairVolume
    rw [integral_Icc_eq_integral_Ioo]
    rfl
  have hsing : (∫ s in 0..t, labelRate u X ω₀ s) =
      ∫ p : ℝ × (Plane × Plane), labelDensity u X ω₀ p ∂(μ.prod pairVolume) := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    rw [integral_prod _ hs]
    change _ = ∫ s in Icc 0 t, ∫ q : Plane × Plane, labelDensity u X ω₀ (s, q) ∂pairVolume
    rw [integral_Icc_eq_integral_Ioo]
    rfl
  simpa only [← hreg, ← hsing] using hlim

/-- Passing the actual fixed-epsilon integral equations to the limit
gives the singular energy equation at every physical time. -/
theorem energy_integral_equation {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    energy ω t = -LogEnergyIntegrability.selfEnergy ω₀ + ∫ s in 0..t, labelRate u X ω₀ s := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R, _, hs⟩ := coarse_support hflow htransport hc hU hspeed
  have hclosed : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0 := by
    filter_upwards [hs t ht] with x hx
    exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  obtain ⟨R₀, _, hs₀⟩ := exists_initial_radius hc
  have hclosed₀ : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R₀ → ω₀ x = 0 :=
    Eventually.of_forall fun x hx => by
      by_contra hn
      exact hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hs₀ x hn).le)
  have hw := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1
  have hwt := (Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop
  have hleft := LogRegularizationLimit.tendsto_energy hw hwt hclosed hεpos hε
  have hright := (LogRegularizationLimit.tendsto_energy h1 hTop hclosed₀ hεpos hε).add
    (tendsto_integral_labelRate hflow htransport h1 hTop hu hspeed hεpos hε ht)
  have heq n : LogRegularizationLimit.energy (ε n) (ω t) =
      LogRegularizationLimit.energy (ε n) ω₀ +
        ∫ s in 0..t, RegularizedLogTransport.labelRate (ε n) u X ω₀ s := by
    exact (RegularizedLogEulerian.energy_eq_labelEnergy (hεpos n) hflow htransport h1 hc hU hspeed ht).2.trans
      (RegularizedLogTransport.labelEnergy_integral_equation (hεpos n) hflow
        (memLp_one_iff_integrable.mp h1) hc hu hU hspeed ht)
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun n => (heq n).symm))

/-- The actual singular logarithmic interaction is AC, with the actual
integrable two-label rate as its a.e. derivative, derived from the
regularization limit rather than assumed as a material law. -/
theorem energy_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (labelDensity u X ω₀) (timeMeasure.prod pairVolume) ∧
      Integrable (labelRate u X ω₀) timeMeasure ∧
      AbsolutelyContinuousOnInterval (energy ω) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (energy ω) (labelRate u X ω₀ t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, energy ω t =
        -LogEnergyIntegrability.selfEnergy ω₀ + ∫ s in 0..t, labelRate u X ω₀ s := by
  have hi := integrable_labelDensity hflow htransport h1 hTop hu hspeed
  have hr : Integrable (labelRate u X ω₀) timeMeasure := hi.integral_prod_left
  have heq := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) =>
    energy_integral_equation hflow htransport h1 hTop hc hu hU hspeed ht
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hr heq
  exact ⟨hi, hr, hac, hd, heq⟩

def firstRateDensity (w : Plane → ℝ) (v : Plane → Plane) (q : Plane × Plane) : ℝ :=
  kernelToDual (KernelMoment.interactionDensity w w q) (v q.1)

def pairRateDensity (w : Plane → ℝ) (v : Plane → Plane) (q : Plane × Plane) : ℝ :=
  kernelToDual (KernelMoment.interactionDensity w w q) (v q.1 - v q.2)

def rate (ω : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  2 * ∫ x : Plane, ω t x * (fderiv ℝ (potential (ω t)) x) (u t x)

theorem integrable_firstRateDensity {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    Integrable (firstRateDensity w v) pairVolume := by
  have hi := KernelMoment.integrable_interactionDensity h1 hTop h1
  have hm : AEStronglyMeasurable (firstRateDensity w v) pairVolume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((kernelToDual.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable).prodMk hv.comp_fst)
  apply (hi.norm.const_mul U).mono' hm
  exact Eventually.of_forall fun q => by
    exact ((kernelToDual (KernelMoment.interactionDensity w w q)).le_opNorm _).trans
      (by rw [kernelToDual.norm_map]; exact
        (mul_le_mul_of_nonneg_left (hspeed q.1) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The actual singular kernel integral commutes with the fixed real
dual/evaluation map only after the complete-space row is integrable. -/
theorem firstRate_integral {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    Integrable (fun x : Plane => w x * (fderiv ℝ (potential w) x) (v x)) volume ∧
      (∫ q : Plane × Plane, firstRateDensity w v q ∂pairVolume) =
        ∫ x : Plane, w x * (fderiv ℝ (potential w) x) (v x) := by
  have hi := integrable_firstRateDensity h1 hTop hv hspeed
  have heq (x : Plane) : (∫ y : Plane, firstRateDensity w v (x, y)) =
      w x * (fderiv ℝ (potential w) x) (v x) := by
    have hrow : Integrable (fun y : Plane => KernelMoment.interactionDensity w w (x, y)) volume := by
      apply ((integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop x).smul (w x)).congr
      exact Eventually.of_forall fun y => by
        simp only [KernelMoment.interactionDensity, Pi.smul_apply, smul_smul]
    let L := (ContinuousLinearMap.apply ℝ ℝ (v x)).comp kernelToDual.toContinuousLinearMap
    have hcomm := L.integral_comp_comm hrow
    change (∫ y : Plane, firstRateDensity w v (x, y)) =
      kernelToDual (∫ y : Plane, KernelMoment.interactionDensity w w (x, y)) (v x) at hcomm
    rw [KernelMoment.integral_interactionDensity_right, map_smul,
      _root_.smul_apply, smul_eq_mul] at hcomm
    rw [(hasFDerivAt_potential h1 hTop hs x).fderiv]
    exact hcomm
  exact ⟨hi.integral_prod_left.congr (Eventually.of_forall heq),
    (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall heq))⟩

theorem pairRateDensity_eq_sum (w : Plane → ℝ) (v : Plane → Plane) (q : Plane × Plane) :
    pairRateDensity w v q = firstRateDensity w v q + firstRateDensity w v q.swap := by
  simp only [pairRateDensity, firstRateDensity, Prod.fst_swap,
    KernelMoment.interactionDensity_swap, map_neg, _root_.neg_apply, map_sub]
  ring

/-- Absolute integrability precedes the swap that gives the factor two. -/
theorem pairRate_integral {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    Integrable (pairRateDensity w v) pairVolume ∧
      (∫ q : Plane × Plane, pairRateDensity w v q ∂pairVolume) =
        2 * ∫ x : Plane, w x * (fderiv ℝ (potential w) x) (v x) := by
  have hi := integrable_firstRateDensity h1 hTop hv hspeed
  have hj := measurePreserving_swap.integrable_comp_of_integrable hi
  have heq : pairRateDensity w v = fun q => firstRateDensity w v q + firstRateDensity w v q.swap :=
    funext (pairRateDensity_eq_sum w v)
  refine ⟨(hi.add hj).congr (Eventually.of_forall fun q => (congrFun heq q).symm), ?_⟩
  rw [heq]
  change (∫ q : Plane × Plane, firstRateDensity w v q +
    (firstRateDensity w v ∘ Prod.swap) q ∂pairVolume) = _
  have hswap : (∫ q : Plane × Plane, (firstRateDensity w v ∘ Prod.swap) q ∂pairVolume) =
      ∫ q : Plane × Plane, firstRateDensity w v q ∂pairVolume :=
    integral_comp_measurePreserving measurePreserving_swap hi.aestronglyMeasurable
  rw [integral_add hi hj, hswap, (firstRate_integral h1 hTop hs hv hspeed).2]
  ring

theorem rate_eq_labelRate_ae {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ t ∂timeMeasure, Integrable (pairRateDensity (ω t) (u t)) pairVolume ∧
      Integrable (fun x : Plane => ω t x * (fderiv ℝ (potential (ω t)) x) (u t x)) volume ∧
      rate ω u t = labelRate u X ω₀ t := by
  obtain ⟨R, _, hs⟩ := coarse_support hflow htransport hc hU hspeed
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  filter_upwards [hu'.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
  have hclosed : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0 := by
    filter_upwards [hs t ht] with x hx
    exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  have hw := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1
  have hwt := (Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop
  have hp := pairRate_integral hw hwt hclosed hut (hspeed t ht)
  have hf := firstRate_integral hw hwt hclosed hut (hspeed t ht)
  have hm := (hflow.inverse_at t ht).measurePreserving
  have hmp := hm.prod hm
  have heq : (fun q : Plane × Plane => pairRateDensity (ω t) (u t) (X t q.1, X t q.2))
      =ᵐ[pairVolume] fun q => labelDensity u X ω₀ (t, q) := by
    filter_upwards [quasiMeasurePreserving_fst.ae (htransport t ht),
      quasiMeasurePreserving_snd.ae (htransport t ht)] with q hqa hqb
    simp only [pairRateDensity, labelDensity, labelInteraction, KernelMoment.interactionDensity,
      extendedFlow_eq X ht, hqa, hqb]
  exact ⟨hp.1, hf.1, hp.2.symm.trans
    ((integral_comp_measurePreserving hmp hp.1.aestronglyMeasurable).symm.trans (integral_congr_ae heq))⟩

/-- The genuine singular energy law with the actual Eulerian potential
rate. It applies to any bounded-speed transported density, without any
self-field or external-field cancellation assumption. -/
theorem energy_transport_eulerian {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (rate ω u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (energy ω) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), HasDerivAt (energy ω) (rate ω u t) t) ∧
      (∀ᵐ t ∂timeMeasure, Integrable (pairRateDensity (ω t) (u t)) pairVolume ∧
        Integrable (fun x : Plane => ω t x * (fderiv ℝ (potential (ω t)) x) (u t x)) volume) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, energy ω t =
        -LogEnergyIntegrability.selfEnergy ω₀ + ∫ s in 0..t, rate ω u s := by
  have hl := energy_transport hflow htransport h1 hTop hc hu hU hspeed
  have hr := rate_eq_labelRate_ae hflow htransport h1 hTop hc hu hU hspeed
  have he : rate ω u =ᵐ[timeMeasure] labelRate u X ω₀ := hr.mono fun _ ht => ht.2.2
  have hrate : Integrable (rate ω u) timeMeasure := hl.2.1.congr he.symm
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : energy ω t =
      -LogEnergyIntegrability.selfEnergy ω₀ + ∫ s in 0..t, rate ω u s := by
    rw [hl.2.2.2.2 t ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      (he.filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))).symm
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hrate heq
  exact ⟨hrate, hac, hd, hr.mono (fun _ ht => ⟨ht.1, ht.2.1⟩), heq⟩

/-- The paper's signed self-energy has the negative Eulerian rate,
with no extra normalization factor in the logarithm or kernel. -/
theorem selfEnergy_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (fun t => -(rate ω u t)) timeMeasure ∧
      AbsolutelyContinuousOnInterval (fun t => LogEnergyIntegrability.selfEnergy (ω t)) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (fun s => LogEnergyIntegrability.selfEnergy (ω s)) (-(rate ω u t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, LogEnergyIntegrability.selfEnergy (ω t) =
        LogEnergyIntegrability.selfEnergy ω₀ - ∫ s in 0..t, rate ω u s := by
  have h := energy_transport_eulerian hflow htransport h1 hTop hc hu hU hspeed
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : LogEnergyIntegrability.selfEnergy (ω t) =
      LogEnergyIntegrability.selfEnergy ω₀ + ∫ s in 0..t, -(rate ω u s) := by
    have he := h.2.2.2.2 t ht
    dsimp only [energy] at he
    rw [intervalIntegral.integral_neg]
    linarith
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation h.1.neg heq
  refine ⟨h.1.neg, hac, hd, fun t ht => ?_⟩
  simpa only [intervalIntegral.integral_neg, sub_eq_add_neg] using heq t ht

end EulerLean.Patch.SingularLogTransport
