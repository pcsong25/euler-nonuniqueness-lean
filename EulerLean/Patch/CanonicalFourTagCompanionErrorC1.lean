import EulerLean.Patch.NeutralCompanionAveragingDifference
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Actual original-flow pair-vector errors with grouped companion decay

Source PDF41--42, the averaging contribution to the vector row of(5.6).
The SAME original canonical-total RLF transports the FOUR physical tags.
Only initial positivity and unit mass are added to the actual145 header;
all current probability classes are derived internally by genuine
measure-preserving transport at the queried INTERIOR physical time.

Honest current OPEN-r carriers and ONE WHOLE convex receiver region per
observer pair contain BOTH doubled observer balls and have clearance ell
to BOTH companion centroids at EVERY point. The static grouped estimate
then gives observerVarSum*6*companionLength/ell^4 and
sourceVarSum*88*(observerLength+2r)/ell^4. Both original observer covariances
remain independent. The second pair is a reindexing of the SAME actual
densities; no different flow, sign, phase or trajectory is selected.

Actual145 pair jets have already cancelled the mutual averaging error.
Subtracting the genuine physical Gamma*point-vector rate and LITERAL
remote-average difference leaves only the companion averaging errors.
Both pair derivatives and these two inverse-fourth-power bounds are
returned. Gamma is arbitrary real and is never divided out.

No current probability, ODE, derivative, error cap, isolated trajectory,
radial profile, clock reset, covariance equality or growth law is input.
No remote Taylor bound, endpoint ordinary jet, stopped outgoing geometry,
Gronwall estimate or complete source(5.6)/(5.7) conclusion is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalFourTagCompanionErrorC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open scoped ENNReal Topology

private theorem remove_point_and_remote (a e v:Plane):a+e+v-a-v=e:=by
  rw [sub_sub,add_assoc,add_sub_add_left_eq_sub,add_sub_cancel_right]

/-- Genuine original pair jets and actual grouped companion averaging bounds. -/
theorem bound_at {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    {t r ell:ℝ} (ht:t∈Ioo (0:ℝ) T) (hr:0<r) (hell:0<ell) (hfar:4*r≤ell)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) r→μ i t x=0)
    {S₁ S₂:Set Plane} (hS₁:Convex ℝ S₁) (hS₂:Convex ℝ S₂)
    (hObs₁:∀i:Fin 4,i=0∨i=2→Metric.closedBall (centroid (μ i) t) (2*r)⊆S₁)
    (hGap₁:∀x∈S₁,ell≤‖x-centroid (μ 1) t‖ ∧ ell≤‖x-centroid (μ 3) t‖)
    (hObs₂:∀i:Fin 4,i=1∨i=3→Metric.closedBall (centroid (μ i) t) (2*r)⊆S₂)
    (hGap₂:∀x∈S₂,ell≤‖x-centroid (μ 0) t‖ ∧ ell≤‖x-centroid (μ 2) t‖) :
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
      (fun s=>canonicalVelocity (Ω s))
    let y:=fun s i=>centroid (μ i) s
    let W:=fun i=>∫x:Plane,μ i t x • V t x
    let v:=fun i=>CorrectedEnergyStatic.variance (μ i t)
    HasDerivAt (fun s=>GeneralPairs.d₁ (y s)) (deriv (fun s=>GeneralPairs.d₁ (y s)) t) t ∧
      HasDerivAt (fun s=>GeneralPairs.d₂ (y s)) (deriv (fun s=>GeneralPairs.d₂ (y s)) t) t ∧
      ‖deriv (fun s=>GeneralPairs.d₁ (y s)) t-
        Γ • GeneralPairs.vectorRate (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t))-
          (W 0-W 2)‖≤|Γ| *((6/ell^4)*‖GeneralPairs.d₂ (y t)‖*(v 0+v 2)+
            ((88/ell^4)*(v 1+v 3))*(‖GeneralPairs.d₁ (y t)‖+2*r)) ∧
      ‖deriv (fun s=>GeneralPairs.d₂ (y s)) t-
        Γ • GeneralPairs.vectorRate (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t))-
          (W 1-W 3)‖≤|Γ| *((6/ell^4)*‖GeneralPairs.d₁ (y t)‖*(v 1+v 3)+
            ((88/ell^4)*(v 0+v 2))*(‖GeneralPairs.d₂ (y t)‖+2*r)) :=by
  dsimp only
  let ρ:=fun i:Fin 4=>μ i t
  let π:Fin 4→Fin 4:=![1,0,3,2]
  let ρ':Fin 4→Plane→ℝ:=fun i=>ρ (π i)
  let y:=fun s i=>centroid (μ i) s
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
    (fun s=>canonicalVelocity (Ω s))
  have hp (i:Fin 4):=IntervalClusterEnergy.transported_patch_properties hT hflow (htr i)
    (h1 i) (hTop i) (hpos i) (hmass i) (Ioo_subset_Icc_self ht)
  have hb₁:=NeutralCompanionAveragingDifference.first_pair ρ
    (fun i=>(hp i).1) (fun i=>(hp i).2.1) (fun i=>(hp i).2.2.1) (fun i=>(hp i).2.2.2)
    hr hell hfar hs hS₁ hObs₁ hGap₁
  have hObs':∀i:Fin 4,i=0∨i=2→Metric.closedBall (CorrectedEnergyStatic.center (ρ' i)) (2*r)⊆S₂:=by
    intro i hi
    rcases hi with rfl|rfl
    · exact hObs₂ 1 (Or.inl rfl)
    · exact hObs₂ 3 (Or.inr rfl)
  have hGap':∀x∈S₂,ell≤‖x-CorrectedEnergyStatic.center (ρ' 1)‖ ∧
      ell≤‖x-CorrectedEnergyStatic.center (ρ' 3)‖:=hGap₂
  have hb₂:=NeutralCompanionAveragingDifference.first_pair ρ'
    (fun i=>(hp (π i)).1) (fun i=>(hp (π i)).2.1)
    (fun i=>(hp (π i)).2.2.1) (fun i=>(hp (π i)).2.2.2)
    hr hell hfar (fun i=>hs (π i)) hS₂ hObs' hGap'
  have hJet:=CanonicalFourTagPairErrorC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ t ht
  refine ⟨hJet.1.differentiableAt.hasDerivAt,hJet.2.1.differentiableAt.hasDerivAt,?_,?_⟩
  · rw [hJet.1.deriv,remove_point_and_remote,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb₁ (abs_nonneg Γ)
  · rw [hJet.2.1.deriv,remove_point_and_remote,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb₂ (abs_nonneg Γ)

end EulerLean.Patch.CanonicalFourTagCompanionErrorC1
