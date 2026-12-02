import EulerLean.Patch.LocalInteriorParameterScalarTransport
import EulerLean.Patch.InteriorScalarTransportFTC
import EulerLean.Foundation.LocalL1MomentContinuity
import EulerLean.Foundation.InteriorIntervalAE
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# Actual closed-time parameter-scalar transport from interior C1 data

The SAME original RLF and exact initial transport derive the actual
strong L1 density path. Original scalar continuity on ONE common compact
closed support tube gives every genuine weighted row and closed moment
continuity. Only compact INTERIOR support tubes must lie inside its C1
domain: actual compact extensions there derive local moment AC and the
original material jet without restarting the original flow.

A proved countable rational cover assembles the SAME original AE jet
before endpoint-safe FTC gives closed moment AC and its EVERY-time
integral equation with the actual initial datum. No original moment AC,
jet, transport PDE, strong density path or endpoint scalar C1 is an input.

The genuine global L1 of the actual material rate is an explicit analytic
budget hypothesis, to be discharged by the source time/material bounds.
The support geometry and actual parameter AC also remain explicit.
Source PDF pp.78--79; this is the original scalar transport prerequisite,
not a completed quantitative moment/support or main theorem.
-/

noncomputable section
namespace EulerLean.Patch.InteriorParameterScalarTransport
open Set Filter MeasureTheory Euler TransportMoment ParameterScalarTransport
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem moment_transport {P : E×Plane → ℝ} {S : Set (E×Plane)}
    (hS : IsOpen S) (hP : ContDiffOn ℝ 1 P S)
    {α : ℝ → E} (hα : AbsolutelyContinuousOnInterval α 0 1)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransport μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0≤U) (hspeed : ∀t∈Icc (0:ℝ) 1,∀x,‖u t x‖≤U)
    {K₀ : Set (E×Plane)} (hK₀ : IsCompact K₀) (hP₀ : ContinuousOn P K₀)
    (hTube : ∀t∈Icc (0:ℝ) 1,∀ᵐx∂(volume:Measure Plane),μ t x≠0→(α t,x)∈K₀)
    (hLocalTube : ∀a∈Ioo (0:ℝ) 1,∀b∈Ioo (0:ℝ) 1,a≤b→
      ∃K:Set (E×Plane),IsCompact K ∧ K⊆S ∧
        ∀t∈Icc a b,∀ᵐx∂(volume:Measure Plane),μ t x≠0→(α t,x)∈K)
    (hRate : Integrable (rate P α μ u) ((volume:Measure ℝ).restrict (Icc 0 1))) :
    Integrable (fun x:Plane=>μ₀ x*P (α 0,x)) volume ∧
      AbsolutelyContinuousOnInterval (moment P α μ) 0 1 ∧
      (∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (moment P α μ) (rate P α μ u t) t) ∧
      ∀t∈Icc (0:ℝ) 1,Integrable (fun x:Plane=>μ t x*P (α t,x)) volume ∧
        moment P α μ t=(∫x:Plane,μ₀ x*P (α 0,x))+∫s in 0..t,rate P α μ u s := by
  have hμ01 : MemLp μ₀ 1 volume := memLp_one_iff_integrable.mpr hμ₀
  let hμ1 (t:Icc (0:ℝ) 1) : MemLp (μ t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow.on_unit htr hμ01 t t.property).1
  have hμc : Continuous (fun t:Icc (0:ℝ) 1=>(hμ1 t).toLp (μ t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow.on_unit htr hμ01
  have hαc : Continuous (fun t:Icc (0:ℝ) 1=>α t) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    simpa only [uIcc_of_le zero_le_one] using hα.continuousOn
  have hM := LocalL1MomentContinuity.continuous_moment hK₀ hP₀
    (fun t:Icc (0:ℝ) 1=>α t) hαc (fun t:Icc (0:ℝ) 1=>μ t)
    hμ1 hμc (fun t=>hTube t t.property)
  have hMC : ContinuousOn (moment P α μ) (Icc (0:ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hM.2
  have hLocal a (ha:a∈Ioo (0:ℝ) 1) b (hb:b∈Ioo (0:ℝ) 1) (hab:a≤b) :
      AbsolutelyContinuousOnInterval (moment P α μ) a b ∧
        ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),
          HasDerivAt (moment P α μ) (rate P α μ u t) t := by
    obtain ⟨K,hK,hKS,hKT⟩ := hLocalTube a ha b hb hab
    exact (LocalInteriorParameterScalarTransport.moment_transport_interior ha hb hab
      hK hS hKS hP hα hflow htr hμ₀ hc hμ hu hU hspeed hKT).2.2
  have hAE : ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 1)),
      HasDerivAt (moment P α μ) (rate P α μ u t) t :=
    InteriorIntervalAE.of_compact_interior (fun a ha b hb hab=>(hLocal a ha b hb hab.le).2)
  have hFTC := InteriorScalarTransportFTC.closed_regularity zero_le_one hMC
    (fun a ha b hb hab=>(hLocal a ha b hb hab).1) hAE hRate
  have hzero : μ 0=ᵐ[volume]μ₀ := by
    filter_upwards [hflow.trajectories,htr 0 (by simp)] with x hx hh
    rwa [hx.2.1] at hh
  have hRows : (fun x:Plane=>μ 0 x*P (α 0,x))=ᵐ[volume]
      fun x=>μ₀ x*P (α 0,x) :=
    hzero.mono (fun x hx=>congrArg (fun z:ℝ=>z*P (α 0,x)) hx)
  have hInitial : Integrable (fun x:Plane=>μ₀ x*P (α 0,x)) volume :=
    (hM.1 ⟨0,by simp⟩).congr hRows
  refine ⟨hInitial,hFTC.1,hAE,?_⟩
  intro t ht
  refine ⟨hM.1 ⟨t,ht⟩,?_⟩
  rw [hFTC.2 t ht]
  congr 1
  exact integral_congr_ae hRows

end EulerLean.Patch.InteriorParameterScalarTransport
