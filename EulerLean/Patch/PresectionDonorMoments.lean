import EulerLean.Patch.ActivatedLargerObserverTailBounds
import EulerLean.Patch.HierarchyBoundedClusterImpulseRateC1
import EulerLean.Foundation.ContinuousIntegratedGronwall

/-! Printed pp. 43–45 and 55. Neutral moments before an outgoing section,
on the original physical clock starting at zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionDonorMoments
open Set Filter MeasureTheory Euler TransportMoment Vortex Scales CorrectedEnergyStatic ConfigurationField
open HierarchyQuietSelectedNeutralUpperC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

private theorem grouped {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {j : ℕ} {t C d : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hDiam : ∀ i l, ‖center (μ j i t)-center (μ j l t)‖ ≤ 2*C*d)
    (hProb : ∀ i, MemLp (μ j i t) ⊤ volume ∧ (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j i t x) ∧
      (∫ x : Plane, μ j i t x)=1)
    (hCore : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center (μ j i t)) d → μ j i t x=0) :
    0 ≤ groupedCost μ j t ∧ groupedCost μ j t ≤ (12*C^2+4)*d^2 := by
  let b := fun i => center (μ j i t)
  let c := SourceRigidResidual.mean b
  have hVar (i : Fin 4) : 0 ≤ variance (μ j i t) ∧ variance (μ j i t) ≤ d^2 := by
    obtain ⟨hTop,hPos,hMass⟩ := hProb i
    have hi := PairVariance.integrable_centered_moments hTop (hCore i) (b i)
    have hB : ∀ᵐ x ∂(volume : Measure Plane), μ j i t x*‖x-b i‖^2 ≤ μ j i t x*d^2 := by
      filter_upwards [hPos,hCore i] with x hx hc
      by_cases hin : x ∈ Metric.closedBall (b i) d
      · have hdist : ‖x-b i‖ ≤ d := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) hx
      · simp only [hc hin,zero_mul,le_refl]
    refine ⟨integral_nonneg_of_ae (hPos.mono fun x hx => mul_nonneg hx (sq_nonneg _)),?_⟩
    simpa only [variance,b,integral_mul_const,hMass,one_mul] using integral_mono_ae hi.2.2 (hi.1.mul_const _) hB
  have hQ : GeneralPairs.q b=((b 0-b 1)+(b 2-b 3))/2 := by
    dsimp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂]; ring
  have hQD : ‖GeneralPairs.q b‖ ≤ 2*C*d := by
    rw [hQ,norm_div]; norm_num only [Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hDiam 0 1) (hDiam 2 3)))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hM1 : GeneralPairs.m₁ b-c=GeneralPairs.q b/2 := by
    dsimp only [GeneralPairs.m₁,GeneralPairs.m₂,GeneralPairs.q,c,SourceRigidResidual.mean,Vortex.centroid]; ring
  have hM2 : GeneralPairs.m₂ b-c=-(GeneralPairs.q b/2) := by
    dsimp only [GeneralPairs.m₁,GeneralPairs.m₂,GeneralPairs.q,c,SourceRigidResidual.mean,Vortex.centroid]; ring
  have hM : ‖GeneralPairs.q b/2‖ ≤ C*d := by
    rw [norm_div]; norm_num only [Complex.norm_ofNat]; linarith only [hQD]
  have hProd (i l : Fin 4) (hm : ‖(b i+b l)/2-c‖ ≤ C*d) :
      ‖b i-b l‖*(‖(b i+b l)/2-c‖+‖b i-b l‖) ≤ 6*C^2*d^2 :=
    (mul_le_mul (hDiam i l) (add_le_add hm (hDiam i l)) (by positivity) (by positivity)).trans_eq (by ring)
  have hP1 := hProd 0 2 (show ‖GeneralPairs.m₁ b-c‖ ≤ C*d by rw [hM1]; exact hM)
  have hP2 := hProd 1 3 (show ‖GeneralPairs.m₂ b-c‖ ≤ C*d by rw [hM2,norm_neg]; exact hM)
  have hS : (∑ i : Fin 4, variance (μ j i t)) ≤ 4*d^2 := by
    calc
      _ ≤ ∑ _i : Fin 4, d^2 := Finset.sum_le_sum fun i _ => (hVar i).2
      _ = _ := by simp
  dsimp only [groupedCost]
  constructor
  · have hS₀ := Finset.sum_nonneg (s:=Finset.univ) (fun (i : Fin 4) _ => (hVar i).1)
    positivity
  · exact (add_le_add (add_le_add hP1 hP2) hS).trans_eq (by ring)

/-- A cluster of bounded diameter with genuine component cores has
bounded grouped second moment and an impulse growing only linearly
from its zero original dipole. The constants are uniform in the cutoff,
index and the length of the compact prefix. -/
theorem compact {q L B δ S C : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hC : 0 ≤ C) (hS : 0 ≤ S) (hS1 : S ≤ 1) (hn : n+1 ≤ N)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) (Z : ℝ → Plane) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let j := n+1
    let d := Scales.d q L j
    let Γ := Gamma q L j
    (∀ t ∈ Icc (0:ℝ) S, ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(R L k:Plane)) (δ*R L k) → μ k i t x=0) →
    (∀ t ∈ Icc (0:ℝ) S, ∀ i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (center (μ j i t)) d → μ j i t x=0) →
    (∀ t ∈ Icc (0:ℝ) S, ∀ i l, ‖center (μ j i t)-center (μ j l t)‖ ≤ 2*C*d) →
    impulse q L μ j 0=0 ∧ ∀ t ∈ Icc (0:ℝ) S,
      0 ≤ groupedCost μ j t ∧ groupedCost μ j t ≤ (12*C^2+4)*d^2 ∧
      ‖impulse q L μ j t‖ ≤ (256*Real.exp 64*(12*C^2+4))*h L^beta q*R L n^(nu q-3)*(Γ*d^2*t) := by
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let j := n+1
  let d := Scales.d q L j
  let Γ := Gamma q L j
  let ω := ClusterVarianceDynamics.clusterVorticity (fun i => Γ*strength i) (μ j)
  let I := TransportMoment.centroid ω
  let F := fun t => HierarchyExteriorFiniteGradient.field q L N j strength (fun k i => μ k i t)
  let A := centroidRate ω F
  let M := 64*h L^beta q
  let D₀ := (256*h L^beta q*R L n^(nu q-3))*Γ*(12*C^2+4)*d^2
  intro hMacro hCore hDiam
  obtain ⟨hFlow,hTr,hΩ1,hΩTop,hInit,hTags,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hPart := Eventually.of_forall (f:=ae (volume : Measure Plane)) (congrFun hInit)
  have h1 (k : ℕ) (hk : k ≤ N) (i : Fin 4) := (hProps k hk i).1
  have hTop (k : ℕ) (hk : k ≤ N) (i : Fin 4) := (hProps k hk i).2.1
  have hPos (k : ℕ) (hk : k ≤ N) (i : Fin 4) := (hProps k hk i).2.2.1
  have hMass (k : ℕ) (hk : k ≤ N) (i : Fin 4) := (hProps k hk i).2.2.2.1
  have hCS (i : Fin 4) := (hProps j hn i).2.2.2.2.1
  have hMeas (i : Fin 4) := (hProps j hn i).2.2.2.2.2
  have hDyn := HierarchySignedImpulseDynamicsC1.at_index zero_lt_one hn hFlow hTr hΩ1 hΩTop μ μ₀
    (fun k _ i => hTags k i) hPart h1 hTop hCS hMeas
  obtain ⟨_,hAC,_,_,hAI,_,hDiff,hFTC⟩ := hDyn
  have hAint : IntegrableOn A (Icc 0 1) := hAI
  have hI₀ : I 0=0 := (TriggeredHierarchyFiniteTagDataC1.initial_impulse p v he ψ j hn).2.2
  have hf := Real.rpow_pos_of_pos (h_pos L) (beta q)
  have hg := Gamma_pos q L j
  have hh := Real.rpow_pos_of_pos (R_pos L n) (nu q-3)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD : 0 ≤ D₀ := by dsimp only [D₀,Γ]; positivity
  have hSub : Icc (0:ℝ) S ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hS1
  have hRate (t : ℝ) (ht : t ∈ Ioo (0:ℝ) S) : ‖A t‖ ≤ M*‖I t‖+D₀ := by
    have htS := Ioo_subset_Icc_self ht
    have ht1 : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hS1⟩
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := HierarchyBoundedClusterImpulseRateC1.at_time zero_lt_one hq hL hScale
      hδ hδmax hn hFlow hTr hΩ1 hΩTop μ μ₀ (fun k _ i => hTags k i) hPart h1 hTop hPos hMass hCS hMeas
      t ht1 (Z t) (hMacro t htS) C hC (hDiam t htS) (hCore t htS)
    change ‖deriv I t‖ ≤ _ at h
    rw [(hDiff t ht1).deriv] at h
    exact h
  have hAE : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 S)), ‖A t‖ ≤ M*‖I t‖+D₀ := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun t ht => hRate t ht)
  have hIC : ContinuousOn (fun t => ‖I t‖) (Icc 0 S) := (hAC.continuousOn.mono (hSub.trans Icc_subset_uIcc)).norm
  have hIntegral (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
      ‖I t‖ ≤ ‖I 0‖+∫ w in 0..t, M*‖I w‖+D₀ := by
    have hst : Icc (0:ℝ) t ⊆ Icc 0 S := Icc_subset_Icc le_rfl ht.2
    have hAi : IntervalIntegrable A volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hAint.mono_set (hst.trans hSub))
    have hDom : IntervalIntegrable (fun w => M*‖I w‖+D₀) volume 0 t := (((hIC.mono hst).const_mul M).add continuousOn_const).intervalIntegrable_of_Icc (μ:=volume) ht.1
    have hCompare := intervalIntegral.integral_mono_ae_restrict ht.1 hAi.norm hDom
      (hAE.filter_mono (ae_mono (Measure.restrict_mono hst le_rfl)))
    calc
      ‖I t‖ = ‖I 0+∫ w in 0..t, A w‖ := congrArg norm (hFTC t (hSub ht))
      _ ≤ ‖I 0‖+‖∫ w in 0..t, A w‖ := norm_add_le _ _
      _ ≤ ‖I 0‖+∫ w in 0..t, ‖A w‖ := add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ _ := add_le_add le_rfl hCompare
  have hG := ContinuousIntegratedGronwall.bound hS hM hIC (f:=fun _ => D₀) intervalIntegrable_const
    (Eventually.of_forall fun _ => hD) hIntegral
  refine ⟨hI₀,?_⟩
  intro t ht
  have hP (i : Fin 4) := ActiveTransportTransfer.properties_of_original_transport (hFlow.inverse_at t (hSub ht))
    (hTags j i t (hSub ht)) (memLp_one_iff_integrable.mp (h1 j hn i)) (hPos j hn i)
  obtain ⟨hB₀,hB⟩ := grouped (d_pos q L j) hC (hDiam t ht) (fun i =>
    ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTags j i) (hTop j hn i) t (hSub ht)).1,
      (hP i).2.1,(hP i).2.2.trans (hMass j hn i)⟩) (hCore t ht)
  have hG' := hG t ht
  simp only [hI₀,norm_zero,zero_add,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hG'
  have hf1 : h L^beta q ≤ 1 := by
    rw [h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos_of_log_eight_le hL).le) (beta_pos hq).le
  have hexp : Real.exp (M*t) ≤ Real.exp 64 := by
    apply Real.exp_le_exp.mpr
    dsimp only [M]
    nlinarith only [mul_le_one₀ hf1 ht.1 (hSub ht).2]
  refine ⟨hB₀,hB,hG'.trans ?_⟩
  calc
    _ ≤ (t*D₀)*Real.exp 64 := mul_le_mul_of_nonneg_left hexp (mul_nonneg ht.1 hD)
    _ = _ := by dsimp only [D₀,Γ,d,j]; ring

end EulerLean.Patch.PresectionDonorMoments
