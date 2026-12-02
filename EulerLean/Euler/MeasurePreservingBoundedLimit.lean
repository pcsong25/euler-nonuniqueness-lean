import EulerLean.Euler.MeasurePreservingLimit
import EulerLean.Foundation.PlaneMeasure
import EulerLean.Euler.BackwardRegularFlow
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual measure preservation of bounded-displacement limits

Common genuine displacement confines the pullback of any compactly supported
continuous scalar test to ONE finite label ball. Actual measurable test rows
and an integrable indicator majorant prove BOTH approximate and limiting tested
integrability BEFORE the integral identities. Primary dominated convergence and
actual MP then preserve every compact continuous test integral.

Fatou first proves map(f,volume) <= volume. Thus the ACTUAL image measure is
locally finite and regular before primary compact-test measure extensionality
identifies it with volume. No preservation/inverse/regularity oracle for the
limit is supplied. A true a.e. pointwise limit, common approximate displacement
and actual approximate MP maps are the honest hypotheses of the generic leaf.

The RLF application derives these inputs at EVERY closed physical time from
actual approximate RLFs, genuine spacetime speed, strongly measurable curve
representatives and ONE common-label all-time uniform trajectory convergence.
No temporal inverse Lipschitz assertion or limiting ODE/inverse is claimed.
-/

noncomputable section
namespace EulerLean.Euler.MeasurePreservingBoundedLimit
open Set Filter MeasureTheory Measure Metric
open scoped Topology CompactlySupported

theorem integral_compact_test {fn:ℕ→Plane→Plane} {f:Plane→Plane} {C:ℝ} (_hC:0≤C)
    (hn:∀n,MeasurePreserving (fn n) volume volume)
    (hb:∀n,∀ᵐ x ∂volume,‖fn n x-x‖≤C)
    (hl:∀ᵐ x ∂volume,Tendsto (fun n↦fn n x) atTop (𝓝 (f x))) (φ:C_c(Plane,ℝ)) :
    Integrable (fun x↦φ (f x)) volume ∧ (∫x,φ (f x))=∫y,φ y := by
  obtain ⟨R,_hR,hs⟩ := φ.hasCompactSupport.isBounded.subset_ball_lt 0 (0:Plane)
  obtain ⟨B,hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let D:Plane→ℝ := (ball (0:Plane) (R+C)).indicator (fun _↦B)
  have hD:Integrable D volume :=
    (integrableOn_const measure_ball_ne_top).integrable_indicator measurableSet_ball
  have hdom (n:ℕ) : ∀ᵐ x ∂volume,‖φ (fn n x)‖≤D x := by
    filter_upwards [hb n] with x hx
    by_cases hxb:x∈ball (0:Plane) (R+C)
    · simpa only [D,indicator_of_mem hxb] using hB (fn n x)
    · have hz:φ (fn n x)=0 := by
        by_contra hbad
        have hsx : fn n x∈ball (0:Plane) R := hs (subset_tsupport _ (Function.mem_support.mpr hbad))
        have hnorm : ‖fn n x‖<R := mem_ball_zero_iff.mp hsx
        have hxx : ‖x‖≤‖fn n x‖+C := by
          have he := norm_add_le (fn n x) (x-fn n x)
          rw [add_sub_cancel] at he
          rw [norm_sub_rev] at he
          exact he.trans (add_le_add le_rfl hx)
        exact hxb (mem_ball_zero_iff.mpr (by linarith))
      simp only [D,indicator_of_notMem hxb,hz,norm_zero,le_refl]
  have hmeas (n:ℕ) : AEStronglyMeasurable (fun x↦φ (fn n x)) volume :=
    (φ.continuous.measurable.comp (hn n).measurable).aestronglyMeasurable
  have hI (n:ℕ) : Integrable (fun x↦φ (fn n x)) volume := hD.mono' (hmeas n) (hdom n)
  have hpoint : ∀ᵐ x ∂volume,Tendsto (fun n↦φ (fn n x)) atTop (𝓝 (φ (f x))) :=
    hl.mono (fun x hx↦φ.continuous.continuousAt.tendsto.comp hx)
  have hfi : Integrable (fun x↦φ (f x)) volume :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hpoint,
      hasFiniteIntegral_of_dominated_convergence hD.hasFiniteIntegral hdom hpoint⟩
  have htest (n:ℕ) : (∫x,φ (fn n x))=∫y,φ y := by
    calc
      _ = ∫y,φ y ∂volume.map (fn n) :=
        (integral_map_of_stronglyMeasurable (hn n).measurable
          (show StronglyMeasurable (fun x:Plane↦φ x) from φ.continuous.stronglyMeasurable)).symm
      _ = _ := by rw [(hn n).map_eq]
  have ht:Tendsto (fun n↦∫x,φ (fn n x)) atTop (𝓝 (∫x,φ (f x))) := by
    apply tendsto_integral_filter_of_dominated_convergence D
    · exact Eventually.of_forall (fun n↦(hI n).aestronglyMeasurable)
    · exact Eventually.of_forall hdom
    · exact hD
    · exact hpoint
  refine ⟨hfi,?_⟩
  apply tendsto_nhds_unique ht
  simpa only [htest] using (tendsto_const_nhds:Tendsto (fun _:ℕ↦∫y,φ y) atTop (𝓝 (∫y,φ y)))

theorem measurePreserving {fn:ℕ→Plane→Plane} {f:Plane→Plane} {C:ℝ} (hC:0≤C)
    (hf:Measurable f) (hn:∀n,MeasurePreserving (fn n) volume volume)
    (hb:∀n,∀ᵐ x ∂volume,‖fn n x-x‖≤C)
    (hl:∀ᵐ x ∂volume,Tendsto (fun n↦fn n x) atTop (𝓝 (f x))) :
    MeasurePreserving f volume volume := by
  have hle : volume.map f≤(volume:Measure Plane) :=
    MeasurePreservingLimit.map_le_of_ae_tendsto hf hn hl
  let : IsLocallyFiniteMeasure (volume.map f) := isLocallyFiniteMeasure_of_le hle
  refine ⟨hf,Measure.ext_of_integral_eq_on_compactlySupported (fun φ↦?_)⟩
  calc
    _ = ∫x,φ (f x) := integral_map_of_stronglyMeasurable hf
      (show StronglyMeasurable (fun x:Plane↦φ x) from φ.continuous.stronglyMeasurable)
    _ = _ := (integral_compact_test hC hn hb hl φ).2

theorem flow_slices {T U:ℝ} (hT:0≤T) (hU:0≤U)
    {un Xn Yn:ℕ→ℝ→Plane→Plane}
    (hfn:∀n,Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    (hspeed:∀n,∀ᵐ z ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod volume),‖un n z.1 z.2‖≤U)
    {Z:Plane→C(Icc (0:ℝ) T,Plane)} (hZm:StronglyMeasurable Z) {φ:ℕ→ℕ}
    (hconv:∀ᵐ x ∂volume,∀ε>0,∀ᶠ n in atTop,∀t:Icc (0:ℝ) T,‖Xn (φ n) t x-Z x t‖<ε) :
    ∀t:Icc (0:ℝ) T,MeasurePreserving (fun x↦Z x t) volume volume := by
  intro t
  have hm:Measurable (fun x↦Z x t) :=
    ((continuous_eval_const t).comp_stronglyMeasurable hZm).measurable
  have hb (n:ℕ) : ∀ᵐ x ∂volume,‖Xn (φ n) t x-x‖≤U*T := by
    filter_upwards [IntervalLogarithmicFlowEstimate.displacement_of_spacetime_bound hT hU
      (hfn (φ n)) (hspeed (φ n))] with x hx
    exact (hx t t.property).trans (mul_le_mul_of_nonneg_left t.property.2 hU)
  have hl:∀ᵐ x ∂volume,Tendsto (fun n↦Xn (φ n) t x) atTop (𝓝 (Z x t)) := by
    filter_upwards [hconv] with x hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hx ε hε] with n hn
    simpa only [dist_eq_norm] using hn t
  exact measurePreserving (mul_nonneg hU hT) hm
    (fun n↦((hfn (φ n)).inverse_at t t.property).measurePreserving) hb hl

end EulerLean.Euler.MeasurePreservingBoundedLimit
