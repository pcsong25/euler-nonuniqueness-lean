import EulerLean.Patch.IntervalParameterTransport

/-!
# Actual local moment transport inside the ORIGINAL physical interval

The original scalar P needs C1 only near the compact active tube on one
closed INTERIOR [a,b]. A genuine compact C1 TEST extension Q preserves P
and its FULL actual jet there. The existing physical-interval transport
calculus tests Q on an honest common compact support tube K0 for [0,T].
K0 need not lie in P's C1 domain. A further cutoff of Q by that calculus
is harmless: neither Q nor its cutoff is a new physical exterior stream.

Genuine weighted row integrability is transferred before moment AC and
actual interior jets. Original rates are identified by the actual full
jet on the selected tube, giving local temporal L1 WITHOUT a global rate
budget. The original alpha, P, u, X/Y, density, datum and physical clock
remain unchanged. No original moment AC/FTC, PDE, assigned jet, endpoint
regularity or global rate L1 is an input. The global K0 premise is genuine
support geometry, not a transport law. Source PDF pp.78--79.
-/

noncomputable section
namespace EulerLean.Patch.IntervalLocalInteriorParameterScalarTransport
open Set Filter MeasureTheory Euler TransportMoment ParameterScalarTransport LocalParameterScalarTransport
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem moment_transport_interior {T:ℝ} (hT:0<T) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) T) (hb:b∈Ioo (0:ℝ) T) (hab:a≤b)
    {P:E×Plane→ℝ} {K S:Set (E×Plane)} (hK:IsCompact K) (hS:IsOpen S) (hKS:K⊆S)
    (hP:ContDiffOn ℝ 1 P S) {α:ℝ→E} (hα:AbsolutelyContinuousOnInterval α 0 T)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀:Integrable μ₀ volume) (hc:HasCompactSupport μ₀)
    (hμ:AEStronglyMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hu:AEStronglyMeasurable (Function.uncurry u)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    {U:ℝ} (hU:0≤U) (hspeed:∀t∈Icc (0:ℝ) T,∀x:Plane,‖u t x‖≤U)
    {K₀:Set (E×Plane)} (hK₀:IsCompact K₀)
    (hFullTube:∀t∈Icc (0:ℝ) T,∀ᵐx∂(volume:Measure Plane),μ t x≠0 → (α t,x)∈K₀)
    (hTube:∀t∈Icc a b,∀ᵐx∂(volume:Measure Plane),μ t x≠0 → (α t,x)∈K) :
    (∀t∈Icc a b,Integrable (fun x:Plane=>μ t x*P (α t,x)) volume) ∧
      Integrable (rate P α μ u) ((volume:Measure ℝ).restrict (Icc a b)) ∧
      AbsolutelyContinuousOnInterval (moment P α μ) a b ∧
      ∀ᵐt∂((volume:Measure ℝ).restrict (Ioo a b)),HasDerivAt (moment P α μ) (rate P α μ u t) t := by
  obtain ⟨Q,hQ,hVal,hJet⟩ := exists_extension hK hS hKS hP
  have hm := IntervalParameterTransport.moment_transport_local hT hK₀ isOpen_univ (subset_univ _)
    hQ.contDiffOn hα hflow htransport hμ₀ hc hμ hu hU hspeed hFullTube
  have hSub:Icc a b⊆Icc (0:ℝ) T := Icc_subset_Icc ha.1.le hb.2.le
  have hValue (t:ℝ) (ht:t∈Icc a b):
      (fun x:Plane=>μ t x*Q (α t,x))=ᵐ[volume]fun x=>μ t x*P (α t,x) := by
    filter_upwards [hTube t ht] with x hx
    by_cases hz:μ t x=0
    · simp only [hz,zero_mul]
    · rw [hVal (hx hz)]
  have hRows (t:ℝ) (ht:t∈Icc a b):Integrable (fun x:Plane=>μ t x*P (α t,x)) volume :=
    (hm.2.2.2.2 t (hSub ht)).1.congr (hValue t ht)
  have hMom (t:ℝ) (ht:t∈Icc a b):moment Q α μ t=moment P α μ t :=
    moment_eq_of_values hVal (hTube t ht)
  have hRate (t:ℝ) (ht:t∈Icc a b):rate Q α μ u t=rate P α μ u t :=
    rate_eq_of_jets hJet (hTube t ht)
  have hRateAE:rate Q α μ u=ᵐ[(volume:Measure ℝ).restrict (Icc a b)]rate P α μ u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hRate t ht
  have hRateI:Integrable (rate P α μ u) ((volume:Measure ℝ).restrict (Icc a b)) :=
    (hm.2.1.mono_measure (Measure.restrict_mono hSub le_rfl)).congr hRateAE
  have hACQ:AbsolutelyContinuousOnInterval (moment Q α μ) a b := hm.2.2.1.mono (by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact hSub)
  have hAC:AbsolutelyContinuousOnInterval (moment P α μ) a b :=
    absolutelyContinuousOnInterval_congr hACQ (by
      intro t ht
      exact hMom t (by simpa only [uIcc_of_le hab] using ht))
  refine ⟨hRows,hRateI,hAC,?_⟩
  filter_upwards [(hm.2.2.2.1).filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo ha.1.le hb.2.le) le_rfl)),ae_restrict_mem measurableSet_Ioo] with t hd ht
  rw [hRate t (Ioo_subset_Icc_self ht)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (hMom s (Ioo_subset_Icc_self hs)).symm

end EulerLean.Patch.IntervalLocalInteriorParameterScalarTransport
