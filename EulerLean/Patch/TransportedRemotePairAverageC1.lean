import EulerLean.Patch.CanonicalFourTagPairDynamicsC1
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Actual transported remote averages on both neutral pairs

Source PDF42, the remote contribution in(5.6). SAME actual invertible
Lagrangian transport and ordinary INITIAL probability data derive current
L1/Top/AE positivity/unit masses. The exterior is LITERALLY total u minus
the WHOLE signed four-tag canonical cluster. This applies directly when
u is the original canonical total, with no replacement forcing field.

ONE honest whole convex region contains ALL doubled current observer
balls. Actual ambient C2 and genuine gradient/Hessian caps hold at EVERY
point of that region. Actual weighted row/variance integrability and
unit-mass centroid cancellation give each quadratic averaging error.
Primary whole-region mean value gives each cross-centroid velocity
bound before the norm triangle bounds the two actual average differences.

No incoming current probability, velocity-average/cross-bound/error law,
centroid ODE, phase, isolated trajectory, clock change or outgoing growth
certificate is supplied. No disjoint-ball Jacobian estimate substitutes
for whole-region clearance. This is an original-time query estimate;
normalized elapsed-time comparison and full5.6/5.7 remain separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TransportedRemotePairAverageC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open scoped ENNReal Topology

theorem bound_at {T:ℝ} (hT:0<T) {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    {t r A H:ℝ} (ht:t∈Icc (0:ℝ) T) (hr:0<r)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (center (μ i t)) r→μ i t x=0)
    {S:Set Plane} (hS:Convex ℝ S)
    (hObs:∀i:Fin 4,Metric.closedBall (center (μ i t)) (2*r)⊆S)
    (hC:∀x∈S,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*Vortex.ConfigurationField.strength j) μ u t) x)
    (hA:∀x∈S,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*Vortex.ConfigurationField.strength j) μ u t) x‖≤A)
    (hH:∀x∈S,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*Vortex.ConfigurationField.strength j) μ u t)) x‖≤H) :
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*Vortex.ConfigurationField.strength j) μ u
    let W:=fun i=>∫x:Plane,μ i t x • V t x
    (∀i,Integrable (fun x:Plane=>μ i t x • V t x) volume ∧
      Integrable (fun x:Plane=>μ i t x*‖x-center (μ i t)‖^2) volume ∧
      ‖W i-V t (center (μ i t))‖≤H*variance (μ i t)) ∧
    ‖W 0-W 2‖≤A*‖center (μ 0 t)-center (μ 2 t)‖+
      H*(variance (μ 0 t)+variance (μ 2 t)) ∧
    ‖W 1-W 3‖≤A*‖center (μ 1 t)-center (μ 3 t)‖+
      H*(variance (μ 1 t)+variance (μ 3 t)) := by
  dsimp only
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*Vortex.ConfigurationField.strength j) μ u
  let W:=fun i:Fin 4=>∫x:Plane,μ i t x • V t x
  have hp (i:Fin 4):=IntervalClusterEnergy.transported_patch_properties hT hflow (htr i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hEach (i:Fin 4):Integrable (fun x:Plane=>μ i t x • V t x) volume ∧
      Integrable (fun x:Plane=>μ i t x*‖x-center (μ i t)‖^2) volume ∧
      ‖W i-V t (center (μ i t))‖≤H*variance (μ i t) := by
    exact CentroidAveragingError.average_centroid_bound hr (hp i).2.1 (hp i).2.2.1 (hp i).2.2.2 (hs i)
      (fun x hx=>hC x (hObs i (by simpa only [Metric.mem_closedBall,dist_eq_norm,CorrectedEnergyStatic.center] using! hx.le)))
      (fun x hx=>hH x (hObs i (by simpa only [Metric.mem_closedBall,dist_eq_norm,CorrectedEnergyStatic.center] using! hx.le)))
  have hIn (i:Fin 4):center (μ i t)∈S:=hObs i (Metric.mem_closedBall_self (by positivity))
  have hPair (i j:Fin 4):‖W i-W j‖≤A*‖center (μ i t)-center (μ j t)‖+
      H*(variance (μ i t)+variance (μ j t)) := by
    have hCross:‖V t (center (μ i t))-V t (center (μ j t))‖≤
        A*‖center (μ i t)-center (μ j t)‖:=
      hS.norm_image_sub_le_of_norm_fderiv_le (fun x hx=>(hC x hx).differentiableAt (by norm_num)) hA
        (hIn j) (hIn i)
    have he:W i-W j=(W i-V t (center (μ i t)))+
        (V t (center (μ i t))-V t (center (μ j t)))+(V t (center (μ j t))-W j) := by module
    rw [he]
    calc
      _≤‖W i-V t (center (μ i t))‖+‖V t (center (μ i t))-V t (center (μ j t))‖+
        ‖V t (center (μ j t))-W j‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _≤H*variance (μ i t)+A*‖center (μ i t)-center (μ j t)‖+H*variance (μ j t) := by
        rw [norm_sub_rev (V t (center (μ j t)))]
        exact add_le_add (add_le_add (hEach i).2.2 hCross) (hEach j).2.2
      _=_ := by ring
  exact ⟨hEach,hPair 0 2,hPair 1 3⟩

end EulerLean.Patch.TransportedRemotePairAverageC1
