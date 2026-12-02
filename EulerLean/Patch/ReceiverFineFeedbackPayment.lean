import EulerLean.Patch.OriginalWeightedFineRows
import EulerLean.Scales.ReceiverComparisonMargins

/-! Printed pp. 55–57. Pay the actual fine feedback coefficients at
one scale, before the realization of the finite stopped history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverFineFeedbackPayment
open Set Filter Euler Vortex Scales HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace ReceiverMaterialSupremum ReceiverFineWeightedIntegral
open SourceNormalizationJetsC1
open scoped Topology

/-- Both source schedules give their respective native clock bounds.
The adjacent schedule controls the inherited age and the total schedule
controls the absolute receiver age throughout the later prefix. -/
theorem scheduled_age {q Csched : ℝ} (hq : 3 ≤ q) (hC : 0 ≤ Csched) :
    ∀ᶠ L : ℝ in atTop, ∀ n N : ℕ, n ≤ N → ∀ te S T : ℝ, 0 ≤ te → 0 ≤ S →
    time te (tau q L n) S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc (n+1) N,tau q L j*(1+ell q L j)) →
    te/tau q L n ≤ 1 ∧ te/tau q L n+S ≤ (Csched+1)*(1+ell q L n) := by
  filter_upwards [SourceComparisonShortClock.eventually_finite_schedule hq hC zero_lt_one] with L hSch
  intro n N hn te S T hte hS hEnd hAll hEntry
  let τ := tau q L n
  let b := fun j => tau q L j*(1+ell q L j)
  let tail := Csched*(∑ j ∈ Finset.Icc (n+1) N,b j)
  have hτ : 0 < τ := tau_pos q L n
  have hℓ : 0 ≤ ell q L n := ell_nonneg hq hSch.1 n
  have hb (j : ℕ) : 0 ≤ b j :=
    mul_nonneg (tau_pos q L j).le (add_nonneg zero_le_one (ell_nonneg hq hSch.1 j))
  have htail : 0 ≤ tail := mul_nonneg hC (Finset.sum_nonneg (fun j _ => hb j))
  have hShort : tail/τ ≤ 1 := (hSch.2.2 n (n+1) N (by omega) tail htail le_rfl).le
  have hI : Finset.Icc n N=insert n (Finset.Icc (n+1) N) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hnmem : n ∉ Finset.Icc (n+1) N := by simp
  have hT : T ≤ Csched*(τ*(1+ell q L n))+tail := by
    change T ≤ Csched*∑ j ∈ Finset.Icc n N,b j at hAll
    rwa [hI,Finset.sum_insert hnmem,mul_add] at hAll
  have hAge : (te/τ+S)*τ ≤ T := by
    rw [add_mul,div_mul_cancel₀ _ hτ.ne',mul_comm S]
    exact hEnd
  refine ⟨(div_le_div_of_nonneg_right hEntry hτ.le).trans hShort,?_⟩
  apply (le_div_iff₀ hτ).2 hAge |>.trans
  calc
    T/τ ≤ (Csched*(τ*(1+ell q L n))+tail)/τ := div_le_div_of_nonneg_right hT hτ.le
    _ = Csched*(1+ell q L n)+tail/τ := by field_simp
    _ ≤ (Csched+1)*(1+ell q L n) := by linarith only [hShort,hℓ]

/-- The sum of the six individual magnitudes, written with the exact
auxiliary and angular variables that the manuscript uses for absorption. -/
def total (v : Components) : ℝ := (v.expanding:ℝ)+(errors 1 v).2.2+v.angle

/-- Each of the three magnitudes used to price feedback is bounded by the total error. -/
theorem component_le {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (v : Components) :
    (v.impulse:ℝ) ≤ total v ∧ (v.chart α:ℝ) ≤ total v ∧ (v.coarse:ℝ) ≤ total v := by
  have h := mul_le_of_le_one_left v.impulse.coe_nonneg hα₁
  dsimp only [total,errors,Components.chart,NNReal.coe_add,NNReal.coe_mul]
  rw [Real.coe_toNNReal _ hα]
  have hA := v.action.coe_nonneg
  have hU := v.expanding.coe_nonneg
  have hV := v.stable.coe_nonneg
  have hP := v.angle.coe_nonneg
  have hX := v.impulse.coe_nonneg
  have hE := v.coarse.coe_nonneg
  exact ⟨by linarith only [hA,hU,hV,hP,hE],by linarith only [h,hE],by linarith only [hA,hU,hV,hP,hX]⟩

/-- On the prescribed age and impulse stops, all three feedback columns
can be made arbitrarily small on one scale. The actual variance source
keeps its factor η². The coefficient tolerance precedes all cutoffs. -/
theorem price {q Cq Cl evt Cy : ℝ} (hq : 3 ≤ q) (hq₀ : 0 ≤ Cq) (hl : 0 ≤ Cl)
    (hev : 0 ≤ evt) (hy : 0 ≤ Cy) {Csched tol : ℝ} (hCs : 0 ≤ Csched) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ H X : ℝ, 0 ≤ H → H ≤ Csched*(1+ell q L n) →
    0 ≤ X → X ≤ 1 → ∀ (Cp Cv : ℝ) (v : Components),
    feedbackPrice Cq Cl Cp Cv (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n)
      evt Cy H X v.impulse (v.chart (positionRatio q L n)) v.coarse ≤ tol*total v+16*Cp*Cv*(eta q L n)^2 := by
  let kI := 2*Cq*(evt+1)
  let kF := 2*Cq*evt+32*Cl
  let kE := 135168*Cl*(5+4*Cy)
  let K := 1+(kI+kF+kE)*(Csched+1)
  have hi : 0 ≤ kI := by dsimp [kI]; positivity
  have hf : 0 ≤ kF := by dsimp [kF]; positivity
  have he : 0 ≤ kE := by dsimp [kE]; positivity
  have hk : 0 < K := by dsimp [K]; positivity
  filter_upwards [ReceiverComparisonMargins.comparison hq (div_pos htol hk) 1,eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro n H X hH hH₁ hX hX₁ Cp Cv v
  let α := positionRatio q L n
  let A := tau q L n*h L^beta q
  let b := ReferenceBox.width q L n+α^2
  let d := (1+ell q L n)*b
  have hα := (positionRatio_pos q L n).le
  have hα₁ : α ≤ 1 := (positionRatio_le_one_eighth hq hL n).trans (by norm_num)
  have hα₂ : α^2 ≤ 1 := pow_le_one₀ hα hα₁
  have hA : 0 ≤ A := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hAW : A ≤ ReferenceBox.width q L n := le_add_of_nonneg_right (sq_nonneg _)
  have hW := hA.trans hAW
  have hbα : α^2 ≤ b := le_add_of_nonneg_left hW
  have hbA : A ≤ b := hAW.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hb := hA.trans hbA
  have hℓ := ell_nonneg hq hL n
  have hℓ₁ : 0 ≤ 1+ell q L n := add_nonneg zero_le_one hℓ
  have hd : 0 ≤ d := mul_nonneg hℓ₁ hb
  have hv := div_nonneg (sq_nonneg (eta q L n)) (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hdTol : d ≤ tol/K := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hℓ₁).trans (by simpa only [pow_one] using hPay n)
  have hElapsed : 1+H ≤ (Csched+1)*(1+ell q L n) := by linarith only [hH₁,hℓ]
  have hCommon : (1+H)*b ≤ (Csched+1)*d :=
    (mul_le_mul_of_nonneg_right hElapsed hb).trans_eq (by dsimp only [d]; ring)
  have hEα := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hH hα₂) hev
  have hBr : evt*α^2*H+X ≤ (evt+1)*(1+H) := by nlinarith only [hEα,hX₁,hH,hev]
  have hI : 2*Cq*α^2*(evt*α^2*H+X) ≤ kI*((Csched+1)*d) := by
    calc
      _ ≤ 2*Cq*(b*((evt+1)*(1+H))) := by
        rw [mul_assoc (2*Cq)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hbα hBr (by positivity) hb) (by positivity)
      _ = kI*((1+H)*b) := by dsimp only [kI]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCommon hi
  have hAH : A*H ≤ (1+H)*b :=
    (mul_le_mul hbA (by linarith : H ≤ 1+H) hH hb).trans_eq (mul_comm _ _)
  have hAB : A ≤ (1+H)*b := hbA.trans (le_mul_of_one_le_left hb (by linarith))
  have hF : 2*Cq*evt*A*H+32*Cl*A ≤ kF*((Csched+1)*d) := by
    have h1 := mul_le_mul_of_nonneg_left hAH (by positivity : 0 ≤ 2*Cq*evt)
    have h2 := mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ 32*Cl)
    exact (by dsimp only [kF]; nlinarith only [h1,h2] : _ ≤ kF*((1+H)*b)).trans (mul_le_mul_of_nonneg_left hCommon hf)
  have hE := mul_le_mul_of_nonneg_left (hAB.trans hCommon) he
  obtain ⟨hXi,hChart,hCoarse⟩ := component_le hα hα₁ v
  have hFactor : 0 ≤ (Csched+1)*d := mul_nonneg (by positivity) hd
  have h1 := mul_le_mul hI hXi v.impulse.coe_nonneg (mul_nonneg hi hFactor)
  have h2 := mul_le_mul hF hChart (v.chart α).coe_nonneg (mul_nonneg hf hFactor)
  have h3 := mul_le_mul hE hCoarse v.coarse.coe_nonneg (mul_nonneg he hFactor)
  have hK := (le_div_iff₀ hk).mp hdTol
  have hTot : 0 ≤ total v := v.impulse.coe_nonneg.trans hXi
  have hSmall : (kI+kF+kE)*((Csched+1)*d)*total v ≤ tol*total v := by
    apply mul_le_mul_of_nonneg_right _ hTot
    dsimp only [K] at hK
    nlinarith only [hK,hd]
  change 2*Cq*α^2*(evt*α^2*H+X)*v.impulse+(2*Cq*evt*A*H+32*Cl*A)*(v.chart α:ℝ)+
    (135168*Cl*A*(5+4*Cy))*v.coarse+_ ≤ _
  dsimp only [kE] at h3
  nlinarith only [h1,h2,h3,hSmall]

/-- A fixed multiplier on the quiet stable-coordinate width is uniformly
small on this same scale, without a change of the quiet Euler family. -/
theorem quiet_width {q C tol : ℝ} (hq : 3 ≤ q) (hC : 0 ≤ C) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, C*ReferenceBox.width q L n ≤ tol := by
  have hC₁ : 0 < C+1 := by linarith
  filter_upwards [ReceiverComparisonMargins.comparison hq (div_pos htol hC₁) 0,eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro n
  have he := (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hv := div_nonneg (sq_nonneg (eta q L n)) he
  have hw : 0 ≤ ReferenceBox.width q L n :=
    add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have h : ReferenceBox.width q L n ≤ tol/(C+1) := by
    have hp := hPay n
    rw [pow_zero,one_mul] at hp
    linarith only [hp,hv,sq_nonneg (positionRatio q L n)]
  linarith only [(le_div_iff₀ hC₁).mp h,hw]

/-- All physical entry terms in the later fine and impulse equations
are individually bounded by the very discrepancy of the preliminary estimate. -/
theorem entry_components (q L κ Λ te : ℝ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) :
    let D := actualDifference q L te n μ Φ 0
    let W := PresectionEntryDiscrepancy.size q L κ Λ n μ Φ G te
    |D.1.1| ≤ W ∧ |D.1.2.1| ≤ W ∧ |D.1.2.2| ≤ W ∧ |D.2.1| ≤ W ∧
      ‖(positionRatio q L n)⁻¹ • D.2.2‖ ≤ W ∧ coordinateMaximum q L κ Λ μ n Φ G te ≤ W := by
  let D := actualParameters q L (μ 1) n (Φ (Fin.last n) 1) te-actualParameters q L (μ 0) n (Φ (Fin.last n) 0) te
  let I := ‖(positionRatio q L n)⁻¹ • D.2.2‖
  let E := coordinateMaximum q L κ Λ μ n Φ G te
  let W := ‖D‖+I+E
  have hI : 0 ≤ I := norm_nonneg _
  have hE : 0 ≤ E := NNReal.coe_nonneg _
  have hW : ‖D‖ ≤ W := (le_add_of_nonneg_right hI).trans (le_add_of_nonneg_right hE)
  have hA := (norm_fst_le D.1).trans ((norm_fst_le D).trans hW)
  have hU := (norm_fst_le D.1.2).trans ((norm_snd_le D.1).trans ((norm_fst_le D).trans hW))
  have hV := (norm_snd_le D.1.2).trans ((norm_snd_le D.1).trans ((norm_fst_le D).trans hW))
  have hP := (norm_fst_le D.2).trans ((norm_snd_le D).trans hW)
  have hXi : I ≤ W := (le_add_of_nonneg_left (norm_nonneg D)).trans (le_add_of_nonneg_right hE)
  have hCoarse : E ≤ W := le_add_of_nonneg_left (add_nonneg (norm_nonneg D) hI)
  simpa only [actualDifference,time,mul_zero,add_zero,Real.norm_eq_abs,PresectionEntryDiscrepancy.size,D,I,E,W,Prod.snd_sub] using
    (show ‖D.1.1‖ ≤ W ∧ ‖D.1.2.1‖ ≤ W ∧ ‖D.1.2.2‖ ≤ W ∧ ‖D.2.1‖ ≤ W ∧ I ≤ W ∧ E ≤ W from
      ⟨hA,hU,hV,hP,hXi,hCoarse⟩)

end EulerLean.Patch.ReceiverFineFeedbackPayment
