import EulerLean.Patch.MatchedOutgoingNeutralEnvelopesC1
import EulerLean.Patch.PhysicalNeutralGradientTails
import EulerLean.Patch.SourceProbabilityCentroidBall

/-! Printed39--45. Every strictly deeper donor has its OWN already activated
material section covering the SAME closed physical interval. Actual stage
packets, not desired cost/impulse/derivative bounds, are the coverage data.
The existence of such simultaneous material coverage is not asserted. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActivatedDeepGradientTails
open Set Filter MeasureTheory Euler Vortex ConfigurationField CorrectedEnergyStatic
open SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open MatchedOutgoingNeutralEnvelopes PhysicalNeutralGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- A common nonnegative geometry bound pays for different literal full-age
packets, including the initially outgoing top's geometry constant four. -/
theorem coefficients_mono {C₀ C₁ K : ℝ} (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ C₁) :
    costCoefficient C₀ K ≤ costCoefficient C₁ K ∧
    impulseCoefficient C₀ K ≤ impulseCoefficient C₁ K := by
  have hsq : C₀^2 ≤ C₁^2 := pow_le_pow_left₀ hC₀ hC 2
  have hFull : fullAgeConstant C₀ K ≤ fullAgeConstant C₁ K := by
    dsimp only [fullAgeConstant]
    exact max_le_max (max_le_max le_rfl (by nlinarith only [hsq])) le_rfl
  have hCost : costCoefficient C₀ K ≤ costCoefficient C₁ K :=
    max_le_max le_rfl hFull
  exact ⟨hCost,mul_le_mul_of_nonneg_left hCost
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)⟩

/-- Literal coverage by actual material sections of the original history.
Only Cgeometry and K enter the common numerical constants; all section
clocks, durations, arc lengths, geometry constants, references and rotations
may differ. The original top retains its literal zero preceding arc. -/
def ActivatedCoverage (q L δ Cgeometry K a b : ℝ) (N n : ℕ)
    (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  ∀ j ∈ Finset.Ico (n+2) (N+1),
    ∃ (T ta sout S E rn ap Rp Cp Cg Tplus CgeometryLocal : ℝ)
      (u : ℝ → VortexState) (rot : Circle),
      0 < T ∧ T ≤ 1 ∧ 0 ≤ ta ∧ 0 ≤ sout ∧ 0 < S ∧ Rp ≤ 2 ∧
      0 ≤ CgeometryLocal ∧ CgeometryLocal ≤ Cgeometry ∧
      let τ := Scales.tau q L j
      let te := time ta τ sout
      te ≤ a ∧ b ≤ te+τ*S ∧ te+τ*S ≤ T ∧
      OutgoingStageData q L T te S rn ap Rp Cp Cg K E N j Ω μ u rot ∧
      FullAgeImpulseData T q L δ Tplus CgeometryLocal K ta sout S N (j-1) Ω μ

/-- The same physical time is converted using each donor's own native clock.
Both true integrability rows and BOTH neutral envelopes follow from its
actual outgoing/full-age packets. No elapsed-time reset is made. -/
theorem envelopes_at {q L B δ Cgeometry K a b t : ℝ} {N n : ℕ} {hq : 1 < q}
    (hK : 16 ≤ K) (p : Parameters q L B N) (v0 : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v0 ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v0 e) (ψ : ℝ)
    (hCover : ActivatedCoverage q L δ Cgeometry K a b N n (e ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ)) (ht : t ∈ Icc a b) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
    ∀ j ∈ Finset.Ico (n+2) (N+1),
      (∀ i, Integrable (fun x : Plane => μ j i t x • x) volume ∧
        Integrable (fun x : Plane => μ j i t x*‖x-center (μ j i t)‖^2) volume) ∧
      0 ≤ groupedCost μ j t ∧
      groupedCost μ j t ≤ costCoefficient Cgeometry K*((Scales.d q L j)^2+Scales.Gamma q L j*t) ∧
      ‖impulse q L μ j t‖ ≤ impulseCoefficient Cgeometry K*Scales.h L^Scales.beta q*
        Scales.R L (j-1)^(Scales.nu q-3)*
        (Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2) := by
  dsimp only
  intro j hj
  have hj1 : 1 ≤ j := by have hh := (Finset.mem_Ico.mp hj).1; omega
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
  have hpred : j-1+1=j := Nat.sub_add_cancel hj1
  obtain ⟨T,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,CgeometryLocal,u,rot,
    hT,hT1,hta,hsout,hS,hRp,hGeometry0,hGeometry,hStart,hStop,hEnd,hOut,hFull⟩ := hCover j hj
  let τ := Scales.tau q L j
  let te := time ta τ sout
  let v := (t-te)/τ
  have hτ : 0 < τ := Scales.tau_pos q L j
  have hv : v ∈ Icc (0:ℝ) S :=
    ⟨div_nonneg (sub_nonneg.mpr (hStart.trans ht.1)) hτ.le,
      (div_le_iff₀ hτ).mpr (by linarith only [ht.2,hStop])⟩
  have hTime : time te τ v=t := by
    dsimp only [time,v]
    field_simp [hτ.ne']
    ring
  have hh := outgoing_at_time (k:=j-1) (by simpa only [hpred] using hjN) hT1 hK hRp hta hsout
    (by simpa only [hpred] using hEnd) p v0 he ψ u rot
    (by simpa only [hpred] using hOut) hFull
    v hv
  have hTime' : time (time ta (Scales.tau q L j) sout) (Scales.tau q L j) v=t := hTime
  rw [hpred] at hh
  simp only [hTime'] at hh
  obtain ⟨hCost,hImpulse⟩ := coefficients_mono (K:=K) hGeometry0 hGeometry
  have hΓ : 0 ≤ Scales.Gamma q L j := (Scales.Gamma_pos q L j).le
  have hFactor : 0 ≤ (Scales.d q L j)^2+Scales.Gamma q L j*t :=
    add_nonneg (sq_nonneg _) (mul_nonneg hΓ hh.1.1)
  have hPoly : 0 ≤ Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2 :=
    add_nonneg (mul_nonneg (mul_nonneg hΓ (sq_nonneg _)) hh.1.1)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hPow : 0 ≤ Scales.h L^Scales.beta q := Real.rpow_nonneg (Scales.h_pos L).le _
  have hRad : 0 ≤ Scales.R L (j-1)^(Scales.nu q-3) := Real.rpow_nonneg (Scales.R_pos L (j-1)).le _
  exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCost hFactor),
    hh.2.2.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hImpulse hPow) hRad) hPoly)⟩

private theorem mean_mem {y : Fin 4 → Plane} {b : Plane} {R : ℝ}
    (h : ∀ i, y i ∈ Metric.closedBall b R) : SourceRigidResidual.mean y ∈ Metric.closedBall b R := by
  have he : SourceRigidResidual.mean y-b=(∑ i : Fin 4, (y i-b))/4 := by
    rw [Fin.sum_univ_four]
    dsimp only [SourceRigidResidual.mean,Vortex.centroid]
    ring
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm,he,norm_div]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (∑ i : Fin 4, ‖y i-b‖)/4 :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (by norm_num)
    _ ≤ (∑ _i : Fin 4, R)/4 := div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => by simpa only [Metric.mem_closedBall,dist_eq_norm] using h i) (by norm_num)
    _ = R := by simp

/-- On a common closed slab, every strictly deeper donor is paid
from its OWN actual section. All doubled receiver observers retain both
true jets. The true receiver mean is localized from original probability
transport and the same current macro carrier, after first integrability.
Positive slabs and their zero-length endpoint restrictions are both allowed. -/
theorem on_interval {q L B δ Cgeometry K a b : ℝ} {N n : ℕ} {hq0 : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hK : 16 ≤ K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hn : n ≤ N)
    (p : Parameters q L B N) (v0 : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v0 ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v0 e) (ψ : ℝ)
    (hCover : ActivatedCoverage q L δ Cgeometry K a b N n (e ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ))
    (hMacro : ∀ t ∈ Icc a b, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall
        (TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(Scales.R L j:Plane))
        (δ*Scales.R L j) → TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ j i t y=0) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
    let CI := impulseCoefficient Cgeometry K
    let CB := costCoefficient Cgeometry K
    let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity
    0 ≤ CI ∧ 0 ≤ CB ∧ 0 ≤ b-a ∧
    ∀ t ∈ Icc a b,
      (∀ x ∈ Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n),
        DeepEstimate q L CI CB t N n μ x) ∧
      (∀ i, Integrable (fun x : Plane => μ n i t x • x) volume) ∧
      SourceRigidResidual.mean (fun i => center (μ n i t)) ∈
        Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n) ∧
      DeepEstimate q L CI CB t N n μ (SourceRigidResidual.mean (fun i => center (μ n i t))) := by
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v0 ψ
  let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity
  obtain ⟨hCB,hCI,_,_⟩ := coefficients (Cgeometry:=Cgeometry) hK
  refine ⟨hCI,hCB,sub_nonneg.mpr hab,?_⟩
  intro t ht
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1,ht.2.trans hb⟩
  obtain ⟨hFlow,_,_,_,_,hTr,hInit,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v0 he ψ
  have hBounds := envelopes_at hK p v0 he ψ hCover ht
  have hDeep (x : Plane) (hx : x ∈ Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n)) :
      DeepEstimate q L (impulseCoefficient Cgeometry K) (costCoefficient Cgeometry K) t N n μ x :=
    deep hq hL hδ hδmax hCI hCB hFlow μ μ₀ (fun j _ i => hTr j i)
      (fun j hj i => (hInit j hj i).1) (fun j hj i => (hInit j hj i).2.1)
      (fun j hj i => (hInit j hj i).2.2.1) (fun j hj i => (hInit j hj i).2.2.2.1)
      ht1 (Z t) x (hMacro t ht) hx
      (fun j hj => (hBounds j hj).2.2.2) (fun j hj => (hBounds j hj).2.2.1)
  have hCurrent (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties zero_lt_one hFlow
    (hTr n i) (hInit n hn i).1 (hInit n hn i).2.1 (hInit n hn i).2.2.1 (hInit n hn i).2.2.2.1 ht1
  have hMom (i : Fin 4) := SourceProbabilityCentroidBall.centroid_mem_closedBall
    (hCurrent i).1 (hCurrent i).2.1 (hCurrent i).2.2.1 (hCurrent i).2.2.2
    (mul_nonneg hδ (Scales.R_pos L n).le) (hMacro t ht n hn i)
  have hMean : SourceRigidResidual.mean (fun i => center (μ n i t)) ∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n) :=
    mean_mem (fun i => (hMom i).2.2)
  refine ⟨hDeep,fun i => (hMom i).1,hMean,hDeep _ ?_⟩
  exact Metric.closedBall_subset_closedBall (by nlinarith only [mul_nonneg hδ (Scales.R_pos L n).le]) hMean

end EulerLean.Patch.ActivatedDeepGradientTails
