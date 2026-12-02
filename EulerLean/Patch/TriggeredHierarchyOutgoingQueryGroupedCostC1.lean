import EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.PairVariance
import EulerLean.Vortex.SourceRigidResidual

/-!
# Actual outgoing grouped cost under the current closed stopping bounds

Printed41--44,69. Ordinary original transport and a genuine centered core
give current probabilities and true first/square integrals internally.
Actual normalized pair and midpoint bounds then control BOTH neutral
products and ALL variances, including physical endpoints and index zero.
No concentration factory, incoming moment, impulse zero or growth law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyOutgoingQueryGroupedCostC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem at_time {q L B K : ℝ} {N : ℕ} {hq : 1 < q}
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e)
    (ψ t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) (hn : n ≤ N)
    (hCore : ∀ i : Fin 4, ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t))
        (Scales.d q L n) → TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t x = 0)
    (hPairs : let y := fun i : Fin 4 => center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t))
      ‖GeneralPairs.d₁ y‖ ≤ 2 ∧ ‖GeneralPairs.d₂ y‖ ≤ 2)
    (hQ : let y := fun i : Fin 4 => center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t))
      ‖GeneralPairs.q y‖ ≤ 7*(K+t/Scales.tau q L n)) :
    let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t
    let d := Scales.d q L n
    let b := fun i => center (μ i)
    let c := SourceRigidResidual.mean b
    (∀ i, Integrable (fun x : Plane => μ i x • x) volume ∧
      Integrable (fun y : Plane => CanonicalSpatialRescaling.density d 1 (μ i) y • y) volume ∧
      center (CanonicalSpatialRescaling.density d 1 (μ i)) = d⁻¹ • b i ∧
      Integrable (fun x : Plane => μ i x*‖x-b i‖^2) volume ∧
      0 ≤ variance (μ i) ∧ variance (μ i) ≤ d^2) ∧
    (‖GeneralPairs.d₁ b‖ ≤ 2*d ∧ ‖GeneralPairs.d₂ b‖ ≤ 2*d) ∧
    (‖GeneralPairs.m₁ b-c‖ ≤ 7*d*(K+t/Scales.tau q L n)/2 ∧
      ‖GeneralPairs.m₂ b-c‖ ≤ 7*d*(K+t/Scales.tau q L n)/2) ∧
    (∑ i : Fin 4, variance (μ i)) ≤ 4*d^2 ∧
    ‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+
      (∑ i : Fin 4, variance (μ i)) ≤ (14*K+12)*d^2+14*Scales.Gamma q L n*t := by
  dsimp only
  let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p v e ψ n i t
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let Γ := Scales.Gamma q L n
  let σ := t/τ
  let b := fun i => center (μ i)
  let y := fun i => center (CanonicalSpatialRescaling.density d 1 (μ i))
  let c := SourceRigidResidual.mean b
  have hd : 0 < d := Scales.d_pos q L n
  have hΓ : 0 < Γ := Scales.Gamma_pos q L n
  obtain ⟨hFlow,_,_,_,_,hTr,hInitial,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hTop (i : Fin 4) : MemLp (μ i) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr n i) (hInitial n hn i).2.1 t ht).1
  have hProb (i : Fin 4) := ActiveTransportTransfer.properties_of_original_transport (hFlow.inverse_at t ht)
    (hTr n i t ht) (memLp_one_iff_integrable.mp (hInitial n hn i).1) (hInitial n hn i).2.2.1
  have hMass (i : Fin 4) : (∫ x : Plane, μ i x) = 1 := (hProb i).2.2.trans (hInitial n hn i).2.2.2.1
  have hCoreNow (i : Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (b i) d → μ i x = 0 := hCore i
  have hMom (i : Fin 4) := SourceProbabilityMoments.centroid hd (hTop i) (hCoreNow i)
  have hY (i : Fin 4) : y i = d⁻¹ • b i := (hMom i).2.2
  have hPhysical (i : Fin 4) : b i = d • y i := by
    rw [hY,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hPair (i j : Fin 4) (hh : ‖y i-y j‖ ≤ 2) : ‖b i-b j‖ ≤ 2*d := by
    rw [hPhysical,hPhysical,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq (mul_comm _ _)
  have hQEq : GeneralPairs.q b = d • GeneralPairs.q y := by
    dsimp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂]
    simp only [hPhysical,←smul_add,smul_div_assoc,←smul_sub]
  have hQBound : ‖GeneralPairs.q b‖ ≤ 7*d*(K+σ) := by
    rw [hQEq,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hQ hd.le).trans_eq (by ring)
  have hMid1 : GeneralPairs.m₁ b-c = GeneralPairs.q b/2 := by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMid2 : GeneralPairs.m₂ b-c = -(GeneralPairs.q b/2) := by
    dsimp only [GeneralPairs.m₁,GeneralPairs.q,GeneralPairs.m₂,c,SourceRigidResidual.mean,Vortex.centroid];ring
  have hMidBound1 : ‖GeneralPairs.m₁ b-c‖ ≤ 7*d*(K+σ)/2 := by
    rw [hMid1,norm_div];norm_num only [Complex.norm_ofNat];linarith only [hQBound]
  have hMidBound2 : ‖GeneralPairs.m₂ b-c‖ ≤ 7*d*(K+σ)/2 := by
    rw [hMid2,norm_neg,norm_div];norm_num only [Complex.norm_ofNat];linarith only [hQBound]
  have hSquareI (i : Fin 4) : Integrable (fun x : Plane => μ i x*‖x-b i‖^2) volume :=
    (PairVariance.integrable_centered_moments (hTop i) (hCoreNow i) (b i)).2.2
  have hVar (i : Fin 4) : 0 ≤ variance (μ i) ∧ variance (μ i) ≤ d^2 := by
    have hPos : ∀ᵐ x ∂(volume:Measure Plane), 0 ≤ μ i x := (hProb i).2.1
    have hBound : ∀ᵐ x ∂(volume:Measure Plane), μ i x*‖x-b i‖^2 ≤ μ i x*d^2 := by
      filter_upwards [hPos,hCoreNow i] with x hx hcx
      by_cases hin : x ∈ Metric.closedBall (b i) d
      · have hh : ‖x-b i‖ ≤ d := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hx
      · simp only [hcx hin,zero_mul,le_refl]
    refine ⟨integral_nonneg_of_ae (hPos.mono fun x hx => mul_nonneg hx (sq_nonneg _)),?_⟩
    have hI : Integrable (μ i) volume := (hProb i).1
    have hh := integral_mono_ae (hSquareI i) (hI.mul_const _) hBound
    simpa only [variance,b,integral_mul_const,hMass i,one_mul] using hh
  have hSum : (∑ i : Fin 4, variance (μ i)) ≤ 4*d^2 :=
    (Finset.sum_le_sum fun i _ => (hVar i).2).trans_eq (by simp)
  have hProduct (i j : Fin 4) (hLen : ‖b i-b j‖ ≤ 2*d)
      (hMid : ‖(b i+b j)/2-c‖ ≤ 7*d*(K+σ)/2) :
      ‖b i-b j‖*(‖(b i+b j)/2-c‖+‖b i-b j‖) ≤ (7*(K+σ)+4)*d^2 :=
    (mul_le_mul hLen (add_le_add hMid hLen)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hClock : Γ*t = σ*d^2 := by
    change Γ*t = (t/(d^2/Γ))*d^2
    field_simp [hd.ne',hΓ.ne']
  refine ⟨fun i => ⟨(hMom i).1,(hMom i).2.1,(hMom i).2.2,hSquareI i,(hVar i).1,(hVar i).2⟩,
    ⟨hPair 0 2 hPairs.1,hPair 1 3 hPairs.2⟩,⟨hMidBound1,hMidBound2⟩,hSum,?_⟩
  have hh := add_le_add (add_le_add (hProduct 0 2 (hPair 0 2 hPairs.1) hMidBound1)
    (hProduct 1 3 (hPair 1 3 hPairs.2) hMidBound2)) hSum
  exact hh.trans_eq (by change _ = (14*K+12)*d^2+14*Γ*t;rw [show 14*Γ*t = 14*(Γ*t) by ring,hClock];ring)

end EulerLean.Patch.TriggeredHierarchyOutgoingQueryGroupedCostC1
