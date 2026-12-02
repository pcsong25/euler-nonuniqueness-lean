import EulerLean.Patch.CanonicalFourTagPairDynamicsC1
import EulerLean.Patch.CentroidDynamics
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Genuine original-flow four-tag centroid approximation error

Source PDF42--44/75: actual canonical centroid dynamics is compared with
its actual physical point field plus the WHOLE-cluster exterior evaluated
at its actual centroid. The SAME original total/tag RLF and ordinary
initial probability data derive all current probabilities internally.
Honest current centered support balls and centroid separation justify
actual singular double-average Taylor bounds; the original variances,
physical circulation and literal hardcoded exterior are retained.

Ambient C2 and its actual Hessian cap are required on EVERY point of each
specified doubled ball before the exterior average is estimated. Genuine
weighted row integrability precedes unit-mass subtraction. The ordinary
centroid derivative is supplied by actual transport at the queried
INTERIOR time; no desired ODE, error law, chart, outgoing trajectory,
phase, concentration estimate or growth certificate is assumed.

This gives the quantitative component error used in later stopped pair
estimates. It does not assert outgoing geometry/growth or the full(5.5).
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalFourTagCentroidErrorC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open scoped ENNReal Topology

private theorem error_scaled (Γ:ℝ) (ρ:Fin 4→Plane→ℝ) (i:Fin 4) :
    ClusterImpulse.internalError (fun j=>Γ*strength j) ρ i=
      Γ • ClusterImpulse.internalError strength ρ i := by
  simp only [ClusterImpulse.internalError,CentroidAveragingError.pointField,
    smul_sub,Finset.smul_sum,smul_smul]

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
    {t r ell H:ℝ} (ht:t∈Ioo (0:ℝ) T) (hr:0<r) (hell:0<ell) (hrl:r≤ell/8)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) r→μ i t x=0)
    (hsep:∀i j:Fin 4,j≠i→ell≤‖centroid (μ i) t-centroid (μ j) t‖)
    (hV:∀i x,‖x-centroid (μ i) t‖<2*r→
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
        (fun s=>canonicalVelocity (Ω s)) t) x)
    (hH:∀i x,‖x-centroid (μ i) t‖<2*r→
      ‖fderiv ℝ (fderiv ℝ (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
        (fun s=>canonicalVelocity (Ω s)) t)) x‖≤H) :
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
      (fun s=>canonicalVelocity (Ω s))
    ∀i,Integrable (fun x:Plane=>μ i t x • (V t x-V t (centroid (μ i) t))) volume ∧
      ‖deriv (centroid (μ i)) t-(Γ • field (fun j=>centroid (μ j) t) i+V t (centroid (μ i) t))‖≤
        (1024*|Γ|/ell^3)*(∑j,CorrectedEnergyStatic.variance (μ j t))+
          H*CorrectedEnergyStatic.variance (μ i t) := by
  dsimp only
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
    (fun s=>canonicalVelocity (Ω s))
  have hp (i:Fin 4):=IntervalClusterEnergy.transported_patch_properties hT hflow (htr i)
    (h1 i) (hTop i) (hpos i) (hmass i) (Ioo_subset_Icc_self ht)
  have hDyn:=CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ
  have hstrength : ∀i:Fin 4,|strength i|=1 := by
    intro i
    fin_cases i <;> norm_num [strength]
  intro i
  have hI:=CentroidAveragingError.internal_centroid_error strength (fun j=>μ j t) i hstrength
    (fun j=>(hp j).1) (fun j=>(hp j).2.1) (fun j=>(hp j).2.2.1) (fun j=>(hp j).2.2.2)
    hr hell hrl hs (hsep i)
  have hErr : ‖ClusterImpulse.internalError strength (fun j=>μ j t) i‖≤
      (1024/ell^3)*∑j,CorrectedEnergyStatic.variance (μ j t) := by
    have he : (∫x:Plane,μ i t x • CentroidAveragingError.internalField strength (fun j=>μ j t) i x)-
        CentroidAveragingError.pointField strength (fun j=>μ j t) i=
          ClusterImpulse.internalError strength (fun j=>μ j t) i := by
      rw [hI.2.1]
      simp only [ClusterImpulse.internalError,CentroidAveragingError.pointField,
        smul_sub,Finset.sum_sub_distrib]
    rw [←he]
    simpa only [Fintype.card_fin,Nat.cast_ofNat,CorrectedEnergyStatic.variance,
      CorrectedEnergyStatic.center,show (256:ℝ)*4=1024 by norm_num] using! hI.2.2.2
  have hScaled : ‖ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i‖≤
      (1024*|Γ|/ell^3)*∑j,CorrectedEnergyStatic.variance (μ j t) := by
    rw [error_scaled,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hErr (abs_nonneg Γ)).trans_eq (by ring)
  have hExt:=CentroidAveragingError.exterior_centroid_error hr (hp i).2.1 (hp i).2.2.1
    (hp i).2.2.2 (hs i) (hV i) (hH i)
  have hAvg : (∫x:Plane,μ i t x • (V t x-V t (centroid (μ i) t)))=
      (∫x:Plane,μ i t x • V t x)-V t (centroid (μ i) t) := by
    have hiV:Integrable (fun x:Plane=>μ i t x • V t x) volume:=
      (hDyn.2.1 t (Ioo_subset_Icc_self ht) i).2.2.1
    have hiC:= (memLp_one_iff_integrable.mp (hp i).1).smul_const (V t (centroid (μ i) t))
    simp_rw [smul_sub]
    rw [integral_sub hiV hiC,integral_smul_const,(hp i).2.2.2,one_smul]
  refine ⟨hExt.1,?_⟩
  rw [((hDyn.2.2 t ht).1 i).deriv]
  change ‖(Γ • field (fun j=>centroid (μ j) t) i+
    (ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i+
      ∫x:Plane,μ i t x • V t x))-
    (Γ • field (fun j=>centroid (μ j) t) i+V t (centroid (μ i) t))‖≤_
  rw [add_sub_add_left_eq_sub,add_sub_assoc,←hAvg]
  exact (norm_add_le _ _).trans (add_le_add hScaled hExt.2)

end EulerLean.Patch.CanonicalFourTagCentroidErrorC1
