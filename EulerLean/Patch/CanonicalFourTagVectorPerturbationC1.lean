import EulerLean.Patch.CanonicalFourTagCompanionErrorC1
import EulerLean.Patch.TransportedRemotePairAverageC1

/-!
# Actual pair-vector perturbations on the original physical clock

Source PDF41--42, the two contributions to the vector row of(5.6).
SAME original canonical-total/tag RLF and INITIAL probability data produce
true derivatives before the literal companion and remote estimates are
combined. Actual mutual averaging errors have already cancelled. BOTH
pair-vector perturbations retain the sharp companion inverse-fourth-power
term and actual remote-gradient/variance terms, with arbitrary physical
Gamma and the original variances.

The companion estimates use their TWO honest whole convex receiver
regions with BOTH source clearances. The remote estimate uses ONE honest
whole convex region containing ALL doubled observer balls, with actual
ambient C2 and genuine gradient/Hessian caps at EVERY point. No incoming
centroid/error/ODE/cross-bound/current-probability oracle is supplied.

These are the actual physical perturbation bounds before elapsed-time
normalization and comparison with the isolated outgoing reference. They
assert no phase, clock reset, isolated trajectory substitution, outgoing
geometry/growth or complete(5.6)/(5.7) conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalFourTagVectorPerturbationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open scoped ENNReal Topology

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
    (hGap₂:∀x∈S₂,ell≤‖x-centroid (μ 0) t‖ ∧ ell≤‖x-centroid (μ 2) t‖)
    {S:Set Plane} (hS:Convex ℝ S)
    (hObs:∀i:Fin 4,Metric.closedBall (centroid (μ i) t) (2*r)⊆S)
    {A H:ℝ}
    (hC:∀x∈S,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t) x)
    (hA:∀x∈S,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t) x‖≤A)
    (hH:∀x∈S,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t)) x‖≤H) :
    let y:=fun s i=>centroid (μ i) s
    let v:=fun i=>CorrectedEnergyStatic.variance (μ i t)
    HasDerivAt (fun s=>GeneralPairs.d₁ (y s)) (deriv (fun s=>GeneralPairs.d₁ (y s)) t) t ∧
      HasDerivAt (fun s=>GeneralPairs.d₂ (y s)) (deriv (fun s=>GeneralPairs.d₂ (y s)) t) t ∧
      ‖deriv (fun s=>GeneralPairs.d₁ (y s)) t-
        Γ • GeneralPairs.vectorRate (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t))‖≤
          |Γ| *((6/ell^4)*‖GeneralPairs.d₂ (y t)‖*(v 0+v 2)+
            ((88/ell^4)*(v 1+v 3))*(‖GeneralPairs.d₁ (y t)‖+2*r))+
              (A*‖GeneralPairs.d₁ (y t)‖+H*(v 0+v 2)) ∧
      ‖deriv (fun s=>GeneralPairs.d₂ (y s)) t-
        Γ • GeneralPairs.vectorRate (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t))‖≤
          |Γ| *((6/ell^4)*‖GeneralPairs.d₁ (y t)‖*(v 1+v 3)+
            ((88/ell^4)*(v 0+v 2))*(‖GeneralPairs.d₂ (y t)‖+2*r))+
              (A*‖GeneralPairs.d₂ (y t)‖+H*(v 1+v 3)) := by
  dsimp only
  have hComp:=CanonicalFourTagCompanionErrorC1.bound_at hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ hpos hmass ht hr hell hfar hs hS₁ hS₂ hObs₁ hGap₁ hObs₂ hGap₂
  have hRem:=TransportedRemotePairAverageC1.bound_at hT hflow Γ μ μ₀ htr h1 hTop hpos hmass
    (Ioo_subset_Icc_self ht) hr hs hS hObs hC hA hH
  have hTriangle {a b:Plane} {C D:ℝ} (ha:‖a-b‖≤C) (hb:‖b‖≤D):‖a‖≤C+D := by
    simpa only [sub_add_cancel] using (norm_add_le (a-b) b).trans (add_le_add ha hb)
  exact ⟨hComp.1,hComp.2.1,hTriangle hComp.2.2.1 hRem.2.1,hTriangle hComp.2.2.2 hRem.2.2⟩

end EulerLean.Patch.CanonicalFourTagVectorPerturbationC1
