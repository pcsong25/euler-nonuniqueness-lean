import EulerLean.Patch.TransportedCanonicalReference

/-!
# The SAME pointwise canonical reference on every genuine prefix

The whole-history reference is kept when a stopped prefix is queried.
Changing the horizon in the choice-based continuous-flow construction is
not a definitional equality. Actual Osgood uniqueness proves equality of
BOTH pointwise forward curves on the prefix, for EVERY label. The actual
canonical adapter derives all continuous field/speed/modulus data from
the original bounded transport; no reference identity or PDE law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem forward_eq_on_prefix {T H U A C:ℝ} {u:ℝ→Plane→Plane}
    (hT:0<T) (hTH:T≤H) (hU:0≤U) (hA:0<A) (hC:0≤C)
    (hRange:1+2*U*H≤A)
    (hu:ContinuousOn (Function.uncurry u) (Icc (0:ℝ) H ×ˢ univ))
    (hSpeed:∀t∈Icc (0:ℝ) H,∀x,‖u t x‖≤U)
    (hMod:∀t∈Icc (0:ℝ) H,∀x y,‖x-y‖≤A→
      ‖u t x-u t y‖≤C*Osgood.osgoodModulus A ‖x-y‖):
    ∀t∈Icc (0:ℝ) T,∀x:Plane,
      IntervalContinuousFlow.forward T u t x=IntervalContinuousFlow.forward H u t x:=by
  have hH:0<H:=hT.trans_le hTH
  have htH (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hTH⟩
  have hRangeT:1+2*U*T≤A:=by nlinarith
  have huT:=hu.mono (Set.prod_mono (Icc_subset_Icc le_rfl hTH) le_rfl)
  have hSpeedT:=fun t ht=>hSpeed t (htH t ht)
  have hModT:=fun t ht=>hMod t (htH t ht)
  have hEq (x:Plane):∀t∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T u t x=IntervalContinuousFlow.forward H u t x:=by
    apply IntervalContinuousFlow.ac_trajectories_unique hT.le hU hA hC
      (by linarith only [hRangeT]) hSpeedT hModT
      (IntervalContinuousFlow.contDiff_forward hT hU hA hC hRangeT huT hSpeedT hModT x).contDiffOn.absolutelyContinuousOnInterval
      (IntervalContinuousFlow.contDiff_forward hH hU hA hC hRange hu hSpeed hMod x).contDiffOn.absolutelyContinuousOnInterval
      ((IntervalContinuousFlow.forward_zero hT hU hA hC hRangeT huT hSpeedT hModT x).trans
        (IntervalContinuousFlow.forward_zero hH hU hA hC hRange hu hSpeed hMod x).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact IntervalContinuousFlow.hasDerivAt_forward hT hU hA hC hRangeT huT hSpeedT hModT
        (Ioo_subset_Icc_self ht) x
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact IntervalContinuousFlow.hasDerivAt_forward hH hU hA hC hRange hu hSpeed hMod
        (htH t (Ioo_subset_Icc_self ht)) x
  exact fun t ht x=>hEq x t ht

theorem reference_eq_on_prefix {T H:ℝ} (hT:0<T) (hTH:T≤H)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} (hTr:Flow.ExactTransportOn H Ω Ω₀ X)
    (h1:MemLp Ω₀ 1 volume) (hTop:MemLp Ω₀ ⊤ volume):
    ∀t∈Icc (0:ℝ) T,
      TransportedCanonicalReference.reference T Ω t=TransportedCanonicalReference.reference H Ω t:=by
  obtain ⟨hu,U,hU,A,hA,C,hC,hRange,hSpeed,hMod⟩:=
    TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) (hT.le.trans hTH)
      (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
      (fun _=>hTr) (fun _=>h1) (fun _=>hTop)
  have he:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hu hSpeed hMod
  exact fun t ht=>forward_eq_on_prefix (u:=fun s=>canonicalVelocity (Ω s))
    hT hTH hU hA hC hRange.le hu hSpeed hMod t ht 0

end EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
