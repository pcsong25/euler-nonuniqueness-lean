import EulerLean.Patch.HierarchyNthSourceGradientClock
import EulerLean.Patch.IntervalCentroidTransport
import EulerLean.Patch.TransportedClusterCanonicalRegularity

/-!
# Actual P/Q/V regularity from the same original canonical transports

Source PDF47--48, the actual nth-source quantities in (5.12)/(5.13).
The SAME original canonical-total RLF transports the total density and
four selected tags. Actual initial total L1/Top gives genuine joint
canonical C0 and one finite physical speed per branch, before any tag
query. The original centroid and variance transport laws then give
actual centroid/variance AC and every-closed-time weighted integrability.
No tag Top or positivity is needed for these regularity conclusions.

The mean is the arithmetic mean of FOUR actual raw centroids; it is not
the relative pair-midpoint offset. The literal P/Q/V definitions from
HierarchyNthSourceGradientClock are retained, with actual continuous
observers and the original unshifted physical time. Their closed C0
precedes genuine temporal L1 on the compact physical interval.

No current support geometry, moment/velocity/rate certificate, variance
cap, desired regularity, relative envelope or P/Q/V ODE is supplied.
Without positivity no nonnegativity of V is asserted. This qualitative
producer does not prove numerical bounds or the later relative closure.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceQuantityRegularityC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open HierarchyNthSourceGradientClock
open scoped Topology ENNReal

theorem properties {T : ℝ} (hT : 0<T) (q L : ℝ) (n k : ℕ)
    {Ω : Fin 2→ℝ→Plane→ℝ} {Ω₀ : Fin 2→Plane→ℝ}
    {X Y : Fin 2→ℝ→Plane→Plane}
    (hflow : ∀κ,Flow.IsInvertibleRegularLagrangianFlowOn T
      (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (hΩtr : ∀κ,Flow.ExactTransportOn T (Ω κ) (Ω₀ κ) (X κ))
    (hΩ1 : ∀κ,MemLp (Ω₀ κ) 1 volume) (hΩTop : ∀κ,MemLp (Ω₀ κ) ⊤ volume)
    (μ : Fin 2→Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 2→Fin 4→Plane→ℝ)
    (htr : ∀κ i,Flow.ExactTransportOn T (μ κ i) (μ₀ κ i) (X κ))
    (h1 : ∀κ i,Integrable (μ₀ κ i) volume) (hc : ∀κ i,HasCompactSupport (μ₀ κ i))
    (hmass : ∀κ i,(∫y:Plane,μ₀ κ i y)=1)
    (hμ : ∀κ i,AEStronglyMeasurable (Function.uncurry (μ κ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (x : Fin 2→ℝ→Plane) (hx : ∀κ,ContinuousOn (x κ) (Icc 0 T)) :
    let P:=fun t=>positionDifference L k (fun i=>μ 0 i t) (fun i=>μ 1 i t) (x 0 t) (x 1 t)
    let Q:=fun t=>shapeDifference q L n (fun i=>μ 0 i t) (fun i=>μ 1 i t)
    let V:=fun t=>varianceFactor q L n (fun i=>μ 0 i t) (fun i=>μ 1 i t)
    (∀κ i,AbsolutelyContinuousOnInterval (fun t=>center (μ κ i t)) 0 T ∧
      AbsolutelyContinuousOnInterval (fun t=>variance (μ κ i t)) 0 T ∧
      ∀t∈Icc (0:ℝ) T,Integrable (fun y:Plane=>μ κ i t y • y) volume ∧
        Integrable (fun y:Plane=>μ κ i t y*‖y-center (μ κ i t)‖^2) volume) ∧
    (∀κ,ContinuousOn (fun t=>mean (fun i=>μ κ i t)) (Icc 0 T)) ∧
    (ContinuousOn P (Icc 0 T) ∧ Integrable P ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (ContinuousOn Q (Icc 0 T) ∧ Integrable Q ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (ContinuousOn V (Icc 0 T) ∧ Integrable V ((volume : Measure ℝ).restrict (Icc 0 T))) := by
  dsimp only
  have hData (κ : Fin 2) : ∀i:Fin 4,
      AbsolutelyContinuousOnInterval (fun t=>center (μ κ i t)) 0 T ∧
      AbsolutelyContinuousOnInterval (fun t=>variance (μ κ i t)) 0 T ∧
      ∀t∈Icc (0:ℝ) T,Integrable (fun y:Plane=>μ κ i t y • y) volume ∧
        Integrable (fun y:Plane=>μ κ i t y*‖y-center (μ κ i t)‖^2) volume := by
    have hField:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
      (fun _=>(1:ℝ)) (μ:=fun _=>Ω κ) (μ₀:=fun _=>Ω₀ κ) (hflow κ)
      (fun _=>hΩtr κ) (fun _=>hΩ1 κ) (fun _=>hΩTop κ)
    have he : ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ))
        (fun _:Unit=>Ω κ)=Ω κ := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    rw [he] at hField
    obtain ⟨hu,U,hU,_,_,_,_,_,hspeed,_⟩:=hField
    have huAE : AEStronglyMeasurable (fun p:ℝ×Plane=>canonicalVelocity (Ω κ p.1) p.2)
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
      simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
        hu.aestronglyMeasurable (μ:=(volume : Measure ℝ).prod (volume : Measure Plane))
          (measurableSet_Icc.prod MeasurableSet.univ)
    intro i
    have hCent:=IntervalCentroidTransport.centroid_transport hT (hflow κ) (htr κ i)
      (h1 κ i) (hc κ i) (hμ κ i) huAE hU hspeed
    have hVar:=IntervalCentroidTransport.variance_transport hT (hflow κ) (htr κ i)
      (h1 κ i) (hc κ i) (hmass κ i) (hμ κ i) huAE hU hspeed
    refine ⟨?_,?_,fun t ht=>⟨hCent.2.2.2.2 t ht,?_⟩⟩
    · exact hCent.2.1
    · change AbsolutelyContinuousOnInterval (MaterialMoment.centeredMoment 1 (μ κ i)) 0 T
      exact hVar.2.1
    · exact (hVar.2.2.2 t ht).1
  have hb (κ : Fin 2) (i : Fin 4) : ContinuousOn (fun t=>center (μ κ i t)) (Icc 0 T) :=
    (hData κ i).1.continuousOn.mono Icc_subset_uIcc
  have hv (κ : Fin 2) (i : Fin 4) : ContinuousOn (fun t=>variance (μ κ i t)) (Icc 0 T) :=
    (hData κ i).2.1.continuousOn.mono Icc_subset_uIcc
  have hm (κ : Fin 2) : ContinuousOn (fun t=>mean (fun i=>μ κ i t)) (Icc 0 T) :=
    (continuousOn_finsetSum Finset.univ (fun i _=>hb κ i)).const_smul (4:ℝ)⁻¹
  have hP : ContinuousOn
      (fun t=>positionDifference L k (fun i=>μ 0 i t) (fun i=>μ 1 i t) (x 0 t) (x 1 t))
      (Icc 0 T) := ((hx 0).sub (hm 0) |>.sub ((hx 1).sub (hm 1))).norm.div_const _
  have hQ : ContinuousOn
      (fun t=>shapeDifference q L n (fun i=>μ 0 i t) (fun i=>μ 1 i t)) (Icc 0 T) :=
    (continuousOn_finsetSum Finset.univ (fun i _=>
      ((hb 0 i).sub (hm 0) |>.sub ((hb 1 i).sub (hm 1))).norm)).div_const _
  have hV : ContinuousOn
      (fun t=>varianceFactor q L n (fun i=>μ 0 i t) (fun i=>μ 1 i t)) (Icc 0 T) :=
    ((continuousOn_finsetSum Finset.univ (fun i _=>hv 0 i)).add
      (continuousOn_finsetSum Finset.univ (fun i _=>hv 1 i))).div_const _
  exact ⟨hData,hm,⟨hP,hP.integrableOn_Icc⟩,⟨hQ,hQ.integrableOn_Icc⟩,⟨hV,hV.integrableOn_Icc⟩⟩

end EulerLean.Patch.HierarchyNthSourceQuantityRegularityC1
