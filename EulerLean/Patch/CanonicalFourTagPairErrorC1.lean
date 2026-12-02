import EulerLean.Patch.CanonicalFourTagPairDynamicsC1
import EulerLean.Patch.NeutralPairCentroidDynamics

/-!
# Actual four-tag pair-vector error with exact mutual cancellation

Source PDF41--42: the neutral-pair mutual averaging error cancels from
its VECTOR equation, while the original shared error survives in its
MIDPOINT equation. Pair labels are(0,2) and(1,3), with physical strengths
Gamma*(+,+,-,-). Both singular product orientations are genuinely
integrable before exchanging variables and using kernel antisymmetry.

The actual error is the singular double average minus the kernel at the
ORIGINAL raw centroids. The vector error contains ONLY the four signed
companion terms. Genuine canonical transport supplies actual current
L1/Top classes and every-interior pair jets before this static identity
is used. Remote averages are the literal integrals against the total
canonical field with the WHOLE signed four-tag cluster removed.

No positivity/unit mass, chart, outgoing geometry, current norm/jet,
shared-error certificate, initial impulse, phase or isolated orbit is
assumed. Gamma is arbitrary real and no division by it occurs. No
endpoint ordinary jet, decay estimate or source(5.6) growth conclusion
is claimed. In particular a constant coarse variance error is NOT used
to replace the missing grouped companion inverse-fourth-power bound.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalFourTagPairErrorC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField CentroidAveragingError
open scoped ENNReal Topology

/-- The actual singular pair average minus its actual raw-centroid point field. -/
def averagingError (ρ:Fin 4→Plane→ℝ) (i j:Fin 4):Plane:=
  pairAverage (ρ i) (ρ j)-kernel (CorrectedEnergyStatic.center (ρ i)-CorrectedEnergyStatic.center (ρ j))

/-- Both mutual orientations are integrable before the exact cancellation. -/
theorem internal_difference (Γ:ℝ) (ρ:Fin 4→Plane→ℝ)
    (h1:∀i,MemLp (ρ i) 1 volume) (hTop:∀i,MemLp (ρ i) ⊤ volume):
    Integrable (KernelMoment.interactionDensity (ρ 0) (ρ 2)) (volume.prod volume) ∧
    Integrable (KernelMoment.interactionDensity (ρ 2) (ρ 0)) (volume.prod volume) ∧
    Integrable (KernelMoment.interactionDensity (ρ 1) (ρ 3)) (volume.prod volume) ∧
    Integrable (KernelMoment.interactionDensity (ρ 3) (ρ 1)) (volume.prod volume) ∧
    ClusterImpulse.internalError (fun j=>Γ*strength j) ρ 0-
      ClusterImpulse.internalError (fun j=>Γ*strength j) ρ 2=
        Γ • (averagingError ρ 0 1-averagingError ρ 0 3-
          averagingError ρ 2 1+averagingError ρ 2 3) ∧
    ClusterImpulse.internalError (fun j=>Γ*strength j) ρ 1-
      ClusterImpulse.internalError (fun j=>Γ*strength j) ρ 3=
        Γ • (averagingError ρ 1 0-averagingError ρ 1 2-
          averagingError ρ 3 0+averagingError ρ 3 2) :=by
  have h02:=NeutralPairCentroidDynamics.pairAverage_swap (h1 0) (hTop 0) (h1 2) (hTop 2)
  have h13:=NeutralPairCentroidDynamics.pairAverage_swap (h1 1) (hTop 1) (h1 3) (hTop 3)
  have he (i:Fin 4):ClusterImpulse.internalError (fun j=>Γ*strength j) ρ i=
      ∑j∈Finset.univ.erase i,(Γ*strength j) • averagingError ρ i j:=by
    simp only [ClusterImpulse.internalError,averagingError,CentroidAveragingError.pointField,
      smul_sub,Finset.sum_sub_distrib,CorrectedEnergyStatic.center]
  have hDiag (i:Fin 4):averagingError ρ i i=0:=by
    have hSelf:pairAverage (ρ i) (ρ i)=0:=KernelMoment.integral_self_interactionDensity_eq_zero (h1 i) (hTop i)
    rw [averagingError,hSelf,sub_self,kernel_zero,sub_zero]
  have hK (a b:Plane):kernel (b-a) = -kernel (a-b):=by
    rw [show b-a=-(a-b) by abel,kernel_neg]
  have he02:averagingError ρ 2 0 = -averagingError ρ 0 2:=by
    rw [averagingError,averagingError,h02.2.2,hK]
    module
  have he13:averagingError ρ 3 1 = -averagingError ρ 1 3:=by
    rw [averagingError,averagingError,h13.2.2,hK]
    module
  refine ⟨h02.1,h02.2.1,h13.1,h13.2.1,?_,?_⟩
  · rw [he,he]
    simp [Fin.sum_univ_four,Finset.sum_erase_eq_sub,strength,he02,hDiag]
    ring
  · rw [he,he]
    simp [Fin.sum_univ_four,Finset.sum_erase_eq_sub,strength,he13,hDiag]
    ring

/-- Actual original-clock vector jets contain only companion averaging errors;
the original midpoint jets retain the common mutual error. -/
theorem source_data {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    let w:=fun i:Fin 4=>Γ*strength i
    let V:=ClusterVarianceDynamics.exteriorField w μ (fun s=>canonicalVelocity (Ω s))
    let y:=fun t i=>centroid (μ i) t
    let A:=fun t i j=>averagingError (fun l=>μ l t) i j
    let W:=fun t i=>∫x:Plane,μ i t x • V t x
    let E:=fun t i=>ClusterImpulse.internalError w (fun j=>μ j t) i+W t i
    ∀t∈Ioo (0:ℝ) T,
      HasDerivAt (fun s=>GeneralPairs.d₁ (y s))
        (Γ • GeneralPairs.vectorRate (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t))+
          Γ • (A t 0 1-A t 0 3-A t 2 1+A t 2 3)+(W t 0-W t 2)) t ∧
      HasDerivAt (fun s=>GeneralPairs.d₂ (y s))
        (Γ • GeneralPairs.vectorRate (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t))+
          Γ • (A t 1 0-A t 1 2-A t 3 0+A t 3 2)+(W t 1-W t 3)) t ∧
      HasDerivAt (fun s=>GeneralPairs.m₁ (y s))
        (Γ • (-kernel (GeneralPairs.d₁ (y t))+
          GeneralPairs.midpointCorrection (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t)))+
          (E t 0+E t 2)/2) t ∧
      HasDerivAt (fun s=>GeneralPairs.m₂ (y s))
        (Γ • (-kernel (GeneralPairs.d₂ (y t))+
          GeneralPairs.midpointCorrection (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t)))+
          (E t 1+E t 3)/2) t :=by
  dsimp only
  let w:=fun i:Fin 4=>Γ*strength i
  let V:=ClusterVarianceDynamics.exteriorField w μ (fun s=>canonicalVelocity (Ω s))
  let y:=fun t i=>centroid (μ i) t
  let W:=fun t i=>∫x:Plane,μ i t x • V t x
  let E:=fun t i=>ClusterImpulse.internalError w (fun j=>μ j t) i+W t i
  have hDyn:=CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ
  intro t ht
  have hCur1 (i:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i)
    (h1 i) t (Ioo_subset_Icc_self ht)).1
  have hCurTop (i:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i)
    (hTop i) t (Ioo_subset_Icc_self ht)).1
  have hCan:=internal_difference Γ (fun i=>μ i t) hCur1 hCurTop
  have he1:E t 0-E t 2=
      Γ • (averagingError (fun l=>μ l t) 0 1-averagingError (fun l=>μ l t) 0 3-
        averagingError (fun l=>μ l t) 2 1+averagingError (fun l=>μ l t) 2 3)+(W t 0-W t 2):=by
    change (_+_)-(_+_)=_
    rw [←sub_add_sub_comm,hCan.2.2.2.2.1]
  have he2:E t 1-E t 3=
      Γ • (averagingError (fun l=>μ l t) 1 0-averagingError (fun l=>μ l t) 1 2-
        averagingError (fun l=>μ l t) 3 0+averagingError (fun l=>μ l t) 3 2)+(W t 1-W t 3):=by
    change (_+_)-(_+_)=_
    rw [←sub_add_sub_comm,hCan.2.2.2.2.2]
  have hp:=hDyn.2.2 t ht
  have hd1:=hp.2.1
  have hd2:=hp.2.2.1
  change HasDerivAt (fun s=>GeneralPairs.d₁ (y s)) (_+(E t 0-E t 2)) t at hd1
  change HasDerivAt (fun s=>GeneralPairs.d₂ (y s)) (_+(E t 1-E t 3)) t at hd2
  rw [he1] at hd1
  rw [he2] at hd2
  exact ⟨hd1.congr_deriv (add_assoc _ _ _).symm,hd2.congr_deriv (add_assoc _ _ _).symm,
    hp.2.2.2.1,hp.2.2.2.2⟩

end EulerLean.Patch.CanonicalFourTagPairErrorC1
