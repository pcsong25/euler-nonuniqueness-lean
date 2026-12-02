import EulerLean.Patch.TriggeredHierarchyTopInitialDataC1
import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Vortex.SourceOutgoingReferenceNorms
import EulerLean.Vortex.SourceOutgoingStopGeometry

/-!
# A genuine separated-pair germ of the actual triggered top configuration

The SAME fixed outgoing orbit supplies only its actual time-zero geometry.
Original canonical transport gives continuous actual core, variance and
centroid monitors before any positive prefix is chosen. The existing six
outgoing stops, together with the variance and upper separation bounds,
are strict initially. Continuity yields one positive PHYSICAL prefix.
No quiet top chart, reference matching, cost, phase path or nonexit is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopSeparatedPrefixC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem exists_prefix {q L B K a ap Rpair C : ℝ} {N : ℕ} {hq : 1 < q}
    (ha : a < 0) (hK : 16 ≤ K) (hap : 0 < ap) (hap1 : ap < 1) (hC : 1 ≤ C)
    (hEta : Scales.eta q L N < Rpair)
    (u : ℝ → VortexState)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2 = 1)
    (hV : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU : 0 < ActualSaddle.U (u 0).1 (u 0).2)
    (hC0 : 0 < Intrinsic.C (u 0).1 (u 0).2)
    (hR : Intrinsic.R (u 0).1 (u 0).2 = 8*K^2)
    (p : Parameters q L B N)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ : ℝ) :
    let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ N i
    let μ0 := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ N i
    let d := Scales.d q L N
    let τ := Scales.tau q L N
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity ((e ψ).vorticity t))
    let σ := SourceSupportRadiusContinuity.rawRadius μ0 F (ClusterCorrectedTransport.centers μ)
    let y := fun t i => center (CanonicalSpatialRescaling.density d 1 (μ i t))
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      ContinuousOn σ (Icc (0 : ℝ) T) ∧
      ContinuousOn (fun t => ∑ i : Fin 4, variance (μ i t)) (Icc (0 : ℝ) T) ∧
      ContinuousOn y (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ i, Integrable (fun x : Plane => μ i t x • x) volume ∧
          Integrable (fun z : Plane => CanonicalSpatialRescaling.density d 1 (μ i t) z • z) volume ∧
          y t i = d⁻¹ • center (μ i t)) ∧
        σ t < d*Rpair ∧ (∑ i : Fin 4, variance (μ i t)) < 8*C*(Scales.a q L N)^2 ∧
        (ap < ‖GeneralPairs.d₁ (y t)‖ ∧ ‖GeneralPairs.d₁ (y t)‖ < 2) ∧
        (ap < ‖GeneralPairs.d₂ (y t)‖ ∧ ‖GeneralPairs.d₂ (y t)‖ < 2) ∧
        (K+t/τ)/4 < ‖GeneralPairs.q (y t)‖ ∧ ‖GeneralPairs.q (y t)‖ < 7*(K+t/τ) ∧
        ∀ i : Fin 4, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.ball (center (μ i t)) (d*Rpair) → μ i t x = 0 := by
  dsimp only
  classical
  let μ := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ N i
  let μ0 := fun i : Fin 4 => TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ N i
  let d := Scales.d q L N
  let τ := Scales.tau q L N
  let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity ((e ψ).vorticity t))
  let σ := SourceSupportRadiusContinuity.rawRadius μ0 F (ClusterCorrectedTransport.centers μ)
  let y := fun t i => center (CanonicalSpatialRescaling.density d 1 (μ i t))
  have hd : 0 < d := Scales.d_pos q L N
  have hτ : 0 < τ := Scales.tau_pos q L N
  have hRp : 0 < Rpair := (Scales.eta_pos q L N).trans hEta
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) hK
  obtain ⟨hFlow,hTr,hTotal1,hTotalTop,_,hTags,hInitial,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hMonitor := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hTr hTotal1 hTotalTop
    μ μ0 (hTags N) (fun i => (hInitial N le_rfl i).1) (fun i => (hInitial N le_rfl i).2.1)
    (fun i => (hInitial N le_rfl i).2.2.1) (fun i => (hInitial N le_rfl i).2.2.2.1)
    (fun i => (hInitial N le_rfl i).2.2.2.2.1) (fun i => (hInitial N le_rfl i).2.2.2.2.2) (0 : Plane)
  dsimp only at hMonitor
  obtain ⟨_,_,hσC,_,hCoreIff,_,_,hVarC,hMom,hyC,_,_,_,_⟩ := hMonitor
  have hTop := TriggeredHierarchyTopInitialDataC1.properties p (u 0) he ψ
  have hCore0 : σ 0 ≤ Scales.a q L N :=
    (hCoreIff 0 ⟨le_rfl,zero_le_one⟩ _ (Scales.a_pos q L N).le).mpr (fun i => by
      obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := hTop.1 i
      exact Eventually.of_forall hc)
  have hσ0 : σ 0 < d*Rpair := hCore0.trans_lt (by
    simpa only [Scales.a,mul_comm] using mul_lt_mul_of_pos_left hEta hd)
  have hVar0 (i : Fin 4) : variance (μ i 0) = (Scales.a q L N)^2/2 := by
    obtain ⟨_,_,_,_,_,_,hv,_,_,_⟩ := hTop.1 i
    exact hv
  have hV0 : (∑ i : Fin 4, variance (μ i 0)) < 8*C*(Scales.a q L N)^2 := by
    simp only [hVar0,Fin.sum_univ_four]
    have hs : 0 < (Scales.a q L N)^2 := sq_pos_of_pos (Scales.a_pos q L N)
    nlinarith only [hs,mul_le_mul_of_nonneg_right hC hs.le]
  let z := SourceArcCenteredReference.reference (Circle.exp ψ) u
  have hY0 (i : Fin 4) : y 0 i = d⁻¹ • (Scales.R L N : Plane) + z 0 i := by
    obtain ⟨_,_,_,_,_,hc,_,_,_,_⟩ := hTop.1 i
    exact hc
  have hD10 : GeneralPairs.d₁ (y 0) = GeneralPairs.d₁ (z 0) := by
    simp only [GeneralPairs.d₁,hY0,add_sub_add_left_eq_sub]
  have hD20 : GeneralPairs.d₂ (y 0) = GeneralPairs.d₂ (z 0) := by
    simp only [GeneralPairs.d₂,hY0,add_sub_add_left_eq_sub]
  have hQ0 : GeneralPairs.q (y 0) = GeneralPairs.q (z 0) := by
    simp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂,hY0]
    ring
  have hRef := SourceOutgoingReferenceNorms.bounds ha hK hu hfree hA hV hU hC0 hR (Circle.exp ψ) 0 (by simp)
  have hPair0 : (ap < ‖GeneralPairs.d₁ (y 0)‖ ∧ ‖GeneralPairs.d₁ (y 0)‖ < 2) ∧
      (ap < ‖GeneralPairs.d₂ (y 0)‖ ∧ ‖GeneralPairs.d₂ (y 0)‖ < 2) := by
    rw [hD10,hD20]
    exact ⟨⟨hap1.trans_le hRef.1.1,hRef.1.2.trans_lt (by norm_num)⟩,
      ⟨hap1.trans_le hRef.2.1.1,hRef.2.1.2.trans_lt (by norm_num)⟩⟩
  have hQlo0 : (K+0)/4 < ‖GeneralPairs.q (y 0)‖ := by
    rw [hQ0]
    have hh := hRef.2.2.1
    nlinarith only [hh,hK0]
  have hQhi0 : ‖GeneralPairs.q (y 0)‖ - 7*(K+0) < 0 := by
    rw [hQ0]
    have hh := hRef.2.2.2
    nlinarith only [hh,hK0]
  let J := Icc (0 : ℝ) (1/τ)
  let σn := fun s => σ (τ*s)
  let yn := fun s => y (τ*s)
  have hRange (s : ℝ) (hs : s ∈ J) : τ*s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg hτ.le hs.1,?_⟩
    exact (mul_le_mul_of_nonneg_left hs.2 hτ.le).trans_eq (by field_simp)
  have hσnC : ContinuousOn σn J := hσC.comp (continuous_const.mul continuous_id).continuousOn hRange
  have hynC : ContinuousOn yn J := hyC.comp (continuous_const.mul continuous_id).continuousOn hRange
  have hVnC : ContinuousOn (fun s => ∑ i : Fin 4, variance (μ i (τ*s))) J :=
    hVarC.comp (continuous_const.mul continuous_id).continuousOn hRange
  have hc (i : Fin 4) : ContinuousOn (fun s => yn s i) J :=
    (continuous_apply i).comp_continuousOn hynC
  have hQnC : ContinuousOn (fun s => GeneralPairs.q (yn s)) J :=
    (((hc 0).add (hc 2)).div_const 2).sub (((hc 1).add (hc 3)).div_const 2)
  have hUpperC : ContinuousOn (fun s => ‖GeneralPairs.q (yn s)‖-7*(K+s)) J :=
    hQnC.norm.sub ((continuousOn_const.add continuousOn_id).const_mul 7)
  have hSixC := SourceOutgoingStopGeometry.continuousOn hσnC hynC d Rpair ap K
  have hSix0 : SourceOutgoingStopGeometry.monitor d Rpair ap K σn yn 0 < 1 :=
    (SourceOutgoingStopGeometry.lt_one_iff hd hRp hap hK0 σn yn 0).mpr
      ⟨by simpa only [σn,mul_zero] using hσ0,
       by simpa only [yn,mul_zero] using hPair0.1,
       by simpa only [yn,mul_zero] using hPair0.2,
       by simpa only [yn,mul_zero] using hQlo0⟩
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl,(one_div_pos.mpr hτ).le⟩
  have hAll : ∀ᶠ s in 𝓝[J] (0 : ℝ),
      SourceOutgoingStopGeometry.monitor d Rpair ap K σn yn s < 1 ∧
      (∑ i : Fin 4, variance (μ i (τ*s))) < 8*C*(Scales.a q L N)^2 ∧
      ‖GeneralPairs.q (yn s)‖-7*(K+s) < 0 := by
    filter_upwards [(hSixC 0 h0).eventually (gt_mem_nhds hSix0),
      (hVnC 0 h0).eventually (gt_mem_nhds (by simpa only [mul_zero] using hV0)),
      (hUpperC 0 h0).eventually (gt_mem_nhds (by simpa only [yn,mul_zero] using hQhi0))] with s hm hv hq
    exact ⟨hm,hv,hq⟩
  obtain ⟨ε,hε,hAllε⟩ := Metric.mem_nhdsWithin_iff.mp hAll
  let sn := min (1/τ) (ε/2)
  let T := τ*sn
  have hsn : 0 < sn := lt_min (one_div_pos.mpr hτ) (half_pos hε)
  have hsnJ : sn ≤ 1/τ := min_le_left _ _
  have hsnε : sn < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hT : 0 < T := mul_pos hτ hsn
  have hT1 : T ≤ 1 := (mul_le_mul_of_nonneg_left hsnJ hτ.le).trans_eq (by field_simp)
  refine ⟨T,hT,hT1,hσC.mono (Icc_subset_Icc le_rfl hT1),
    hVarC.mono (Icc_subset_Icc le_rfl hT1),hyC.mono (Icc_subset_Icc le_rfl hT1),?_⟩
  intro t ht
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hT1⟩
  have hs : t/τ ∈ Icc (0 : ℝ) sn :=
    ⟨div_nonneg ht.1 hτ.le,(div_le_iff₀ hτ).mpr (by simpa only [T,mul_comm] using ht.2)⟩
  have hst : τ*(t/τ) = t := by field_simp
  have hh := hAllε ⟨by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
      using hs.2.trans_lt hsnε,⟨hs.1,hs.2.trans hsnJ⟩⟩
  have hGeometry := (SourceOutgoingStopGeometry.lt_one_iff hd hRp hap hK0 σn yn (t/τ)).mp hh.1
  simp only [σn,yn,hst] at hGeometry
  have hVariance : (∑ i : Fin 4, variance (μ i t)) < 8*C*(Scales.a q L N)^2 := by
    simpa only [hst] using hh.2.1
  have hUpper : ‖GeneralPairs.q (y t)‖ < 7*(K+t/τ) := by
    have hhi : ‖GeneralPairs.q (y t)‖-7*(K+t/τ) < 0 := by simpa only [yn,hst] using hh.2.2
    linarith only [hhi]
  refine ⟨hMom t ht1,hGeometry.1,hVariance,hGeometry.2.1,hGeometry.2.2.1,hGeometry.2.2.2,hUpper,?_⟩
  intro i
  have hCarrier := (hCoreIff t ht1 _ (SourceSupportRadiusContinuity.rawRadius_nonneg μ0 F
    (ClusterCorrectedTransport.centers μ) t)).mp le_rfl i
  filter_upwards [hCarrier] with x hx hout
  exact hx (fun hin => hout (Metric.closedBall_subset_ball hGeometry.1 hin))

end EulerLean.Patch.TriggeredHierarchyTopSeparatedPrefixC1
