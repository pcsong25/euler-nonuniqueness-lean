import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.TransportMoment
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Patch.HierarchyOutgoingRemoteParameters
import EulerLean.Vortex.SourceOutgoingWholePairGeometry

/-!
# Actual whole neutral-pair regions stay in the doubled remote macroball

Source PDF31--32,41--42. Original tag transport and honest current macrocarriers
first give genuine weighted first integrability and actual centroid localization.
The midpoint of EITHER neutral pair then lies in the SAME macroball. The ENTIRE
midpoint-centered ball of radius d_n*(1+2r), including all connecting segments,
lies in the doubled macroball. No larger-region or centroid certificate is input.

The numerical premise 2*d_n <= delta*R_n is supplied for ALL indices by the ONE
HierarchyOutgoingRemoteParameters choice at fixed radius 1/2, before cutoffs,
flows or queries. This module makes no additional L choice. Geometry and the
original physical closed-time query remain honest inputs; no time jet is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairMacroRegionC1
open Set Filter MeasureTheory Euler
open Vortex SourceOutgoingWholePairGeometry
open scoped ENNReal Topology

/-- The literal neutral-pair midpoint and its WHOLE region are macro-localized. -/
theorem pair_region_subset {d r R:ℝ} (hd:0≤d) (hr:r≤1/4) (hMargin:2*d≤R)
    (b:Vortex.ConfigurationField.Configuration) (c:Plane) (P:Finset (Fin 4))
    (hP:P={0,2} ∨ P={1,3})
    (hCenters:∀j∈P,b j∈Metric.closedBall c R) :
    pairMidpoint b P∈Metric.closedBall c R ∧
    Metric.closedBall (pairMidpoint b P) (d*(1+2*r))⊆Metric.closedBall c (2*R):=by
  have hMid (x y:Plane):midpoint ℝ x y=(x+y)/2:=by
    simp only [midpoint_eq_smul_add,invOf_eq_inv,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
  have hCenter:pairMidpoint b P∈Metric.closedBall c R:=by
    rcases hP with rfl|rfl
    · simpa only [pairMidpoint,if_pos rfl,ite_true,GeneralPairs.m₁,hMid] using
        (convex_closedBall c R).midpoint_mem (hCenters 0 (by simp)) (hCenters 2 (by simp))
    · have hne:({1,3}:Finset (Fin 4))≠{0,2}:=by decide
      simpa only [pairMidpoint,if_neg hne,GeneralPairs.m₂,hMid] using
        (convex_closedBall c R).midpoint_mem (hCenters 1 (by simp)) (hCenters 3 (by simp))
  have hRadius:d*(1+2*r)≤R:=by
    have hTwo:2*r≤1:=by
      calc
        _≤2*(1/4:ℝ):=mul_le_mul_of_nonneg_left hr (by norm_num)
        _≤1:=by norm_num
    calc
      _≤d*(1+1):=mul_le_mul_of_nonneg_left (add_le_add le_rfl hTwo) hd
      _=2*d:=by ring
      _≤R:=hMargin
  refine ⟨hCenter,Metric.closedBall_subset_closedBall' ?_⟩
  calc
    _≤R+R:=add_le_add hRadius (Metric.mem_closedBall.mp hCenter)
    _=2*R:=by ring

/-- Original transport produces actual first moments BEFORE the whole pair region. -/
theorem at_time {T q L δ r:ℝ} {n:ℕ}
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀j,Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1:∀j,MemLp (μ₀ j) 1 volume) (hTop:∀j,MemLp (μ₀ j) ⊤ volume)
    (hpos:∀j,∀ᵐx∂(volume:Measure Plane),0≤μ₀ j x)
    (hmass:∀j,(∫x:Plane,μ₀ j x)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z:Plane)
    (hδ:0≤δ) (hr:r≤1/4) (hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (hcarrier:∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n)→μ j t x=0)
    (P:Finset (Fin 4)) (hP:P={0,2} ∨ P={1,3}) :
    (∀j,Integrable (fun x:Plane=>μ j t x • x) volume ∧
      TransportMoment.centroid (μ j) t∈
        Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n)) ∧
    pairMidpoint (fun j=>TransportMoment.centroid (μ j) t) P∈
      Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n) ∧
    Metric.closedBall (pairMidpoint (fun j=>TransportMoment.centroid (μ j) t) P)
      (Scales.d q L n*(1+2*r))⊆
        Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=by
  have hCenters (j:Fin 4):Integrable (fun x:Plane=>μ j t x • x) volume ∧
      TransportMoment.centroid (μ j) t∈
        Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j t ht) (memLp_one_iff_integrable.mp (h1 j)) (hpos j)
    have hCur1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (h1 j) t ht).1
    have hCurTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j) (hTop j) t ht).1
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall hCur1 hCurTop hp.2.1
      (hp.2.2.trans (hmass j)) (mul_nonneg hδ (Scales.R_pos L n).le) (hcarrier j)
    exact ⟨hh.1,hh.2.2⟩
  have hh:=pair_region_subset (Scales.d_pos q L n).le hr hMargin
    (fun j=>TransportMoment.centroid (μ j) t) (Z+(Scales.R L n:Plane)) P hP
    (fun j _=>(hCenters j).2)
  refine ⟨hCenters,hh.1,?_⟩
  simpa only [mul_assoc] using hh.2

end EulerLean.Patch.HierarchyOutgoingPairMacroRegionC1
