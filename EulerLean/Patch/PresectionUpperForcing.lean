import EulerLean.Patch.PresectionReceiverTail
import EulerLean.Scales.PresectionComparisonClock

/-! Printed pp. 48 and 55. The two original upper fields are small on
the preliminary interval, before a relative shooting phase is needed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionUpperForcing
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open PresectionReceiverTail PresectionComparisonClock HierarchyQuietSelectedNeutralUpperC1
open MatchedOutgoingNeutralEnvelopes ActivatedLargerObserverTailBounds
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedSpace

private theorem quiet_tail {q L t : ℝ} {N n : ℕ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (hN : NeutralData q L N μ) (ht : t ∈ Icc (0:ℝ) 1)
    (hShort : t/tau q L n ≤ 1) :
    tailWeight q L t N n μ ≤ (64*impulseConstant+192*costConstant)*epsilon q L n*timeRatio q L n := by
  have hCI : 0 ≤ impulseConstant := by dsimp only [impulseConstant]; positivity
  have hCB : 0 ≤ costConstant := by norm_num [costConstant]
  have hI (j : ℕ) (hj : j ∈ Finset.Ico (n+1) (N+1)) :=
    ((hN j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2 t ht).2.2.2
      (Nat.zero_lt_of_lt (lt_of_lt_of_le (Nat.lt_succ_self n) (Finset.mem_Ico.mp hj).1))
  have hB (j : ℕ) (hj : j ∈ Finset.Ico (n+1) (N+1)) :=
    ((hN j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2 t ht).2.2.1
  obtain ⟨hi,hb⟩ := DeepNeutralTail.weights hq hL hCI hCB ht.1 (le_refl (0:ℝ)) n n N
    (fun j => ‖impulse q L μ j t‖) (fun j => groupedCost μ j t) hI
    (fun j hj => by simpa only [mul_zero,add_zero] using hB j hj)
  simp only [div_self (Gamma_pos q L (n+1)).ne',one_pow,div_self (Real.rpow_pos_of_pos (R_pos L n) (nu q-3)).ne',
    mul_one,zero_div,add_zero] at hi hb
  have hε := epsilon_pos (L_pos_of_log_eight_le hL) q n
  have hs := div_nonneg ht.1 (tau_pos q L n).le
  have hP := (prices hq hL ⟨hs,hShort⟩ n).2.2.1
  have hid := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*impulseConstant*epsilon q L n by positivity)
  unfold tailWeight
  dsimp only [timeRatio] at hP hid ⊢
  nlinarith only [hi,hb,hid]

/-- One fixed coefficient controls the two actual coarse-tail costs and
the fine gradients and Hessians, at their respective physical balls.
It is chosen before the time, scale and finite cutoff. -/
theorem exists_bound {K C : ℝ} (hK : 16 ≤ K) (hC : 0 ≤ C) :
    ∃ A ≥ (1:ℝ), ∀ {q L B δ t CU CP : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L → 0 < δ → δ ≤ 1/64 →
    t ∈ Icc (0:ℝ) 1 → t/tau q L n ≤ 1 → n+1 ≤ N →
    ∀ (p : Parameters q L B N) (v₀ : VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v₀ ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p v₀ e → ∀ (ψ : ℝ) (Z : ℝ → Plane),
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ e ψ
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    let Ω := (e ψ).vorticity
    let UT := HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    let UQ := HierarchyNormalizedRemoteSplit.upper q L N n strength μQ t
    let cQ := SourceRigidResidual.mean (fun i => center (μQ n i t))
    let τ := tau q L n
    let Rn := R L n
    let P := A*epsilon q L n*source q L n (t/τ)
    NeutralData q L N μQ → UpperData q L δ CU CP N μQ →
    (∀ w ∈ Icc (0:ℝ) t, ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z w+(R L k:Plane)) (δ*R L k) → μ k i w x=0) →
    CompactThrough q L C t (n+1) μ →
    (∀ m, n+1 ≤ m → m+1 ≤ N → CompactThrough q L C t (m+1) μ ∨ OutgoingAt q L δ C K t N m Ω μ) →
    tailWeight q L t N n μQ+tailWeight q L t N n μ ≤ P ∧
    (∀ k ≤ n, ∀ x ∈ Metric.closedBall (Z t+(R L k:Plane)) (2*δ*R L k),
      HasFDerivAt UT (fderiv ℝ UT x) x ∧ HasFDerivAt (fderiv ℝ UT) (fderiv ℝ (fderiv ℝ UT) x) x ∧
      (τ/Rn)*‖UT x‖ ≤ P ∧ τ*‖fderiv ℝ UT x‖ ≤ P ∧ (τ*Rn)*‖fderiv ℝ (fderiv ℝ UT) x‖ ≤ P) ∧
    ∀ x ∈ Metric.closedBall cQ (2*d q L n), HasFDerivAt UQ (fderiv ℝ UQ x) x ∧
      HasFDerivAt (fderiv ℝ UQ) (fderiv ℝ (fderiv ℝ UQ) x) x ∧
      τ*‖fderiv ℝ UQ x‖ ≤ P ∧ (τ*Rn)*‖fderiv ℝ (fderiv ℝ UQ) x‖ ≤ P := by
  let CI := impulseCoefficient C K
  let CB := costCoefficient C K
  let Qi := impulseConstant
  let Qb := costConstant
  let A := 1+2000*(CI+CB+Qi+Qb)
  obtain ⟨hcb,hci,_,_⟩ := coefficients (Cgeometry:=C) hK
  have hqi : 0 ≤ Qi := by dsimp only [Qi,impulseConstant]; positivity
  have hqb : 0 ≤ Qb := by norm_num [Qb,costConstant]
  have hA : 1 ≤ A := by dsimp only [A,CI,CB]; linarith only [hcb,hci,hqi,hqb]
  refine ⟨A,hA,?_⟩
  intro q L B δ t CU CP N n hq₀ hq hL hScale hδ hδmax ht hShort hn p v₀ eQ e he ψ Z
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ e ψ
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let ε := epsilon q L n
  let τ := tau q L n
  let s := t/τ
  let r := timeRatio q L n
  let G := radialRatio L (n+1)^(2*nu q)
  let H := radialRatio L n^(nu q-3)*G
  let r' := tau q L (n+2)/τ
  let W := source q L n s
  intro hN hU hMacro hAdj hMix
  obtain ⟨_,_,hTtail,hTF⟩ := PresectionReceiverTail.at_time hq hL hScale hδ hδmax hK hC ht hn p v₀ he ψ Z hMacro hAdj hMix
  have hQtail := quiet_tail hq hL hN ht hShort
  have hQF := PhysicalNeutralGradientTails.quiet hq hL hN hU ((Nat.le_succ n).trans hn) ht
  obtain ⟨hTI,hTB,hQI,hrW⟩ := prices hq hL ⟨div_nonneg ht.1 (tau_pos q L n).le,hShort⟩ n
  have heps : 0 < ε := epsilon_pos (L_pos_of_log_eight_le hL) q n
  have hW : 0 ≤ W := (timeRatio_pos q L n).le.trans hrW
  have hbase : 0 ≤ ε*W := mul_nonneg heps.le hW
  have hpI : CI*ε*(positionRatio q L n)^2*(r*s+2*H*(r'*s+s^2)) ≤ 4*CI*(ε*W) := by
    exact (mul_assoc ..).le.trans ((mul_le_mul_of_nonneg_left hTI (mul_nonneg hci heps.le)).trans_eq (by ring))
  have hpB : CB*ε*(r+2*G*(r'+s)) ≤ 2*CB*(ε*W) :=
    (mul_le_mul_of_nonneg_left hTB (mul_nonneg hcb heps.le)).trans_eq (by ring)
  have hpQ : (positionRatio q L n)^2*(r*s+s^2) ≤ 2*W :=
    hQI.trans (mul_le_mul_of_nonneg_left hrW (by norm_num))
  have hFee (a b c d : ℝ) (hc : a*CI+b*CB+c*Qi+d*Qb ≤ A) :
      (a*CI+b*CB+c*Qi+d*Qb)*(ε*W) ≤ A*ε*W :=
    (mul_le_mul_of_nonneg_right hc hbase).trans_eq (mul_assoc _ _ _).symm
  have hFine (a b c d : ℝ) (ha : a ≤ 2000) (hb : b ≤ 2000) (hc : c ≤ 2000) (hd : d ≤ 2000) :
      (a*CI+b*CB+c*Qi+d*Qb)*(ε*W) ≤ A*ε*W := by
    apply hFee
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_right ha hci,mul_le_mul_of_nonneg_right hb hcb,
      mul_le_mul_of_nonneg_right hc hqi,mul_le_mul_of_nonneg_right hd hqb]
  have hqr := mul_le_mul_of_nonneg_left hrW (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hqi)
    (mul_nonneg (by norm_num) hqb)) heps.le : 0 ≤ (64*Qi+192*Qb)*ε)
  refine ⟨?_,?_,?_⟩
  · have hPay := hFine 64 192 64 192 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change tailWeight q L t N n μQ+tailWeight q L t N n μ ≤ A*ε*W
    have hT : tailWeight q L t N n μ ≤ 16*(CI*ε*(positionRatio q L n)^2*(r*s+2*H*(r'*s+s^2)))+96*(CB*ε*(r+2*G*(r'+s))) := hTtail
    change tailWeight q L t N n μQ ≤ (64*Qi+192*Qb)*ε*r at hQtail
    nlinarith only [hT,hQtail,hpI,hpB,hqr,hPay]
  · intro k hk x hx
    obtain ⟨h₁,h₂,hv,hg,hh⟩ := hTF k hk x hx
    let DI := CI*ε*(positionRatio q L n)^2*(r*s+2*H*(r'*s+s^2))
    let DB := CB*ε*(r+2*G*(r'+s))
    have pay (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 4*a ≤ 2000) (hb' : 2*b ≤ 2000) : a*DI+b*DB ≤ A*ε*W := by
      have hP := hFine (4*a) (2*b) 0 0 ha' hb' (by norm_num) (by norm_num)
      have hI : a*DI ≤ a*(4*CI*(ε*W)) := mul_le_mul_of_nonneg_left hpI ha
      have hB : b*DB ≤ b*(2*CB*(ε*W)) := mul_le_mul_of_nonneg_left hpB hb
      nlinarith only [hI,hB,hP]
    exact ⟨h₁,h₂,hv.trans (pay 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      hg.trans (pay 16 96 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      hh.trans (pay 96 768 (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩
  · intro x hx
    obtain ⟨_,h₁,h₂,hg,hh⟩ := hQF x hx
    have pay (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 2*a ≤ 2000) (hb' : b ≤ 2000) :
        (a*(Qi*(positionRatio q L n)^2*(r*s+s^2))+b*(Qb*r))*ε ≤ A*ε*W := by
      have hP := hFine 0 0 (2*a) b (by norm_num) (by norm_num) ha' hb'
      have hI := mul_le_mul_of_nonneg_left hpQ (mul_nonneg (mul_nonneg ha hqi) heps.le)
      have hB := mul_le_mul_of_nonneg_left hrW (mul_nonneg (mul_nonneg hb hqb) heps.le)
      nlinarith only [hI,hB,hP]
    exact ⟨h₁,h₂,((div_le_iff₀ heps).mp hg).trans (pay 32 192 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      ((div_le_iff₀ heps).mp hh).trans (pay 192 1536 (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩

end EulerLean.Patch.PresectionUpperForcing
