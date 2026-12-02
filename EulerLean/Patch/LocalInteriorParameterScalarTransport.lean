import EulerLean.Patch.LocalParameterScalarTransport

/-!
# Genuine local moment AC on an interior tube of the ORIGINAL flow

The original scalar is C1 only near one compact parameter/support tube
on a closed interior interval. ONE actual global C1 extension preserves
its values and FULL actual jet there. The original full-flow parameter
transport theorem is applied to that extension, without restarting or
renormalizing the flow, parameter path, initial datum or physical time.

Per-time weighted values and rates are identified BEFORE integrability
and moment regularity are transferred. Restricted extension-moment AC
and actual closed-tube equality give original moment AC, while genuine
neighborhood equality gives the AE original material jet in the open
interior. No global original-scalar regularity, endpoint C1, moment/jet
or transport-law certificate is assumed. Source PDF p.78, the local AC
ingredient for the actual parameter-dependent adapted moment FTC.
-/

noncomputable section
namespace EulerLean.Patch.LocalInteriorParameterScalarTransport
open Set Filter MeasureTheory Euler TransportMoment ParameterScalarTransport LocalParameterScalarTransport
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem moment_transport_interior {a b:ℝ} (ha:a∈Ioo (0:ℝ) 1) (hb:b∈Ioo (0:ℝ) 1) (hab:a≤b)
    {P:E×Plane→ℝ} {K S:Set (E×Plane)} (hK:IsCompact K) (hS:IsOpen S) (hKS:K⊆S)
    (hP:ContDiffOn ℝ 1 P S) {α:ℝ→E} (hα:AbsolutelyContinuousOnInterval α 0 1)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransport μ μ₀ X)
    (hμ₀:Integrable μ₀ volume) (hc:HasCompactSupport μ₀)
    (hμ:AEStronglyMeasurable (Function.uncurry μ) WeakEquation.spacetimeVolume)
    (hu:AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U:ℝ} (hU:0≤U) (hspeed:∀t∈Icc (0:ℝ) 1,∀x:Plane,‖u t x‖≤U)
    (hTube:∀t∈Icc a b,∀ᵐx∂(volume:Measure Plane),μ t x≠0 → (α t,x)∈K) :
    (∀t∈Icc a b,Integrable (fun x:Plane=>μ t x*P (α t,x)) volume) ∧
      Integrable (rate P α μ u) ((volume:Measure ℝ).restrict (Icc a b)) ∧
      AbsolutelyContinuousOnInterval (moment P α μ) a b ∧
      ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),HasDerivAt (moment P α μ) (rate P α μ u t) t := by
  obtain ⟨Q,hQ,hVal,hJet⟩:=exists_extension hK hS hKS hP
  have hm:=ParameterScalarTransport.moment_transport hQ hα hflow htransport hμ₀ hc hμ hu hU hspeed
  have hSub:Icc a b⊆Icc (0:ℝ) 1:=Icc_subset_Icc ha.1.le hb.2.le
  have hValue (t:ℝ) (ht:t∈Icc a b):
      (fun x:Plane=>μ t x*Q (α t,x))=ᵐ[volume]fun x=>μ t x*P (α t,x):=by
    filter_upwards [hTube t ht] with x hx
    by_cases hz:μ t x=0
    · simp only [hz,zero_mul]
    · rw [hVal (hx hz)]
  have hMom (t:ℝ) (ht:t∈Icc a b):moment Q α μ t=moment P α μ t:=
    moment_eq_of_values hVal (hTube t ht)
  have hRate (t:ℝ) (ht:t∈Icc a b):rate Q α μ u t=rate P α μ u t:=
    rate_eq_of_jets hJet (hTube t ht)
  have hRateAE:rate Q α μ u=ᵐ[(volume:Measure ℝ).restrict (Icc a b)]rate P α μ u:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hRate t ht
  have hRateI:Integrable (rate P α μ u) ((volume:Measure ℝ).restrict (Icc a b)):=
    (hm.2.2.1.mono_measure (Measure.restrict_mono hSub le_rfl)).congr hRateAE
  have hACQ:AbsolutelyContinuousOnInterval (moment Q α μ) a b:=hm.2.2.2.1.mono (by
    rw [uIcc_of_le hab,uIcc_of_le zero_le_one]
    exact hSub)
  have hAC:AbsolutelyContinuousOnInterval (moment P α μ) a b:=
    absolutelyContinuousOnInterval_congr hACQ (by
      intro t ht
      exact hMom t (by simpa only [uIcc_of_le hab] using ht))
  refine ⟨fun t ht=>(hm.2.2.2.2.2 t (hSub ht)).1.congr (hValue t ht),hRateI,hAC,?_⟩
  filter_upwards [(hm.2.2.2.2.1).filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo ha.1.le hb.2.le) le_rfl)),ae_restrict_mem measurableSet_Ioo] with t hd ht
  rw [hRate t (Ioo_subset_Icc_self ht)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (hMom s (Ioo_subset_Icc_self hs)).symm

end EulerLean.Patch.LocalInteriorParameterScalarTransport
