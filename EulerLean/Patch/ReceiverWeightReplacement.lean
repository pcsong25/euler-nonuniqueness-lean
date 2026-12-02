import EulerLean.Foundation.FullAgeQuadraticWeightedCost
import EulerLean.Vortex.ReceiverShootingPhaseInterval
import EulerLean.Patch.TriggeredHierarchyTopInitializationUniformC1

/-! Printed pp. 57–59. Compare the actual effective weight with the
model exponential, first on the early section and then on its tail.
The forcing may have either sign. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverWeightReplacement
open Set Filter MeasureTheory Vortex CurrentWeightedDifferenceIntegral ReceiverCoefficient
open scoped Topology

private theorem tail {l b S : ℝ} (hl : 0 < l) (hb : 0 ≤ b) (hbS : b ≤ S) :
    (∫ s in b..S, Real.exp (-l*s)*(1+s)) ≤
      Real.exp (-l*b)*(1+b)*(1/l+1/l^2) := by
  let P := fun s : ℝ => -Real.exp (-l*s)*((1+s)/l+1/l^2)
  have hd (s : ℝ) : HasDerivAt P (Real.exp (-l*s)*(1+s)) s := by
    have hExp := ((hasDerivAt_id s).const_mul (-l)).exp
    have hLin := (((hasDerivAt_id s).const_add 1).div_const l).add_const (1/l^2)
    convert! (hExp.mul hLin).neg using 1
    · funext x; simp [P]
    · simp only [id_eq,mul_one]
      field_simp [hl.ne']
      ring
  have hc : Continuous (fun s : ℝ => Real.exp (-l*s)*(1+s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  have hP : P S ≤ 0 := by
    have hS := hb.trans hbS
    dsimp only [P]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (by positivity)
  have hVar : 1/l^2 ≤ (1+b)*(1/l^2) := le_mul_of_one_le_left (by positivity) (by linarith only [hb])
  calc
    _ ≤ -P b := by linarith only [hP]
    _ = Real.exp (-l*b)*((1+b)/l+1/l^2) := by dsimp only [P]; ring
    _ ≤ Real.exp (-l*b)*((1+b)/l+(1+b)*(1/l^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl ((1+b)/l)) hVar) (Real.exp_pos _).le
    _ = Real.exp (-l*b)*(1+b)*(1/l+1/l^2) := by ring

/-- The error in the primitive of the effective rate appears only before
the cutoff. The late term keeps the exact half-rate exponential at that
cutoff, uniformly over every stopped endpoint. -/
theorem compare {lam : ℝ} (hlam : 0 < lam) {b S E G : ℝ} (hb : 0 ≤ b) (hS : 0 ≤ S)
    (hE : 0 ≤ E) (hE1 : E ≤ 1) (hG : 0 ≤ G) (a f : ℝ → ℝ)
    (ha : IntegrableOn a (Icc 0 S)) (hLower : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s)
    (hf : ContinuousOn f (Icc (0:ℝ) S)) (hGrowth : ∀ s ∈ Icc (0:ℝ) S, |f s| ≤ G*(1+s))
    (hEarly : ∀ s ∈ Icc (0:ℝ) (min b S), |∫ t in 0..s, a t-lam| ≤ E) :
    let l := lam/2
    let err := fun s => (weight a s-Real.exp (-lam*s))*f s
    IntegrableOn err (Icc (0:ℝ) S) ∧
      (∫ s in 0..S, |err s|) ≤
        2*G*(1/l+1/l^2)*(E+Real.exp (-l*b)*(1+b)) := by
  dsimp only
  let l := lam/2
  let W := 1/l+1/l^2
  let kernel := fun s : ℝ => Real.exp (-l*s)*(1+s)
  let err := fun s : ℝ => (weight a s-Real.exp (-lam*s))*f s
  have hl : 0 < l := half_pos hlam
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  obtain ⟨_,_,hWgt⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  obtain ⟨hw,hMax,_,_⟩ := hWgt (s0:=0) (r:=0) hS le_rfl le_rfl zero_le_one a ha hLower
  have hexp : Continuous (fun s : ℝ => Real.exp (-lam*s)) := by fun_prop
  have hec : ContinuousOn err (Icc (0:ℝ) S) := (hw.sub hexp.continuousOn).mul hf
  have hk : Continuous kernel := by dsimp only [kernel]; fun_prop
  have hAI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha
  have hComp (s : ℝ) (hs : 0 ≤ s) : Real.exp (-lam*s) ≤ Real.exp (-l*s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp only [l]; linarith only [hlam]) hs)
  have hPrefix (X : ℝ) (hX : 0 ≤ X) (hXS : X ≤ S) (hXb : X ≤ b) :
      (∫ s in 0..X, |err s|) ≤ 2*G*W*E := by
    have hXsub : Icc (0:ℝ) X ⊆ Icc 0 S := Icc_subset_Icc le_rfl hXS
    have hMaj (s : ℝ) (hs : s ∈ Icc (0:ℝ) X) : |err s| ≤ (2*G*E)*kernel s := by
      let J := ∫ t in 0..s, a t-lam
      have hJ : |J| ≤ E := hEarly s ⟨hs.1,le_min (hs.2.trans hXb) (hs.2.trans hXS)⟩
      have hi := hAI.mono_set (show uIcc (0:ℝ) s ⊆ uIcc 0 S by
        rw [uIcc_of_le hs.1,uIcc_of_le hS]; exact Icc_subset_Icc le_rfl (hs.2.trans hXS))
      have hJE : J=(∫ t in 0..s, a t)-lam*s := by
        dsimp only [J]
        rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const]
        simp only [smul_eq_mul,sub_zero,mul_comm]
      have hwEq : weight a s = Real.exp (-lam*s)*Real.exp (-J) := by
        dsimp only [weight]
        rw [←Real.exp_add,hJE]
        congr 1
        ring
      have hdiff : |weight a s-Real.exp (-lam*s)| ≤ Real.exp (-l*s)*(2*E) := by
        rw [hwEq,←mul_sub_one,abs_mul,abs_of_pos (Real.exp_pos _)]
        have hh := Real.abs_exp_sub_one_le (x:=-J) (by simpa only [abs_neg] using hJ.trans hE1)
        rw [abs_neg] at hh
        exact mul_le_mul (hComp s hs.1) (hh.trans (mul_le_mul_of_nonneg_left hJ (by norm_num))) (abs_nonneg _) (Real.exp_pos _).le
      change |(weight a s-Real.exp (-lam*s))*f s| ≤ _
      rw [abs_mul]
      exact (mul_le_mul hdiff (hGrowth s (hXsub hs)) (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [kernel]; ring)
    have hInt := intervalIntegral.integral_mono_on (μ:=volume) hX ((hec.abs.mono hXsub).intervalIntegrable_of_Icc hX)
      ((hk.intervalIntegrable 0 X).const_mul (2*G*E)) hMaj
    rw [intervalIntegral.integral_const_mul] at hInt
    have hK : (∫ s in 0..X, kernel s) ≤ W := by
      simpa only [kernel,W,mul_zero,Real.exp_zero,add_zero,mul_one,one_mul] using tail hl (b:=0) le_rfl hX
    exact (hInt.trans (mul_le_mul_of_nonneg_left hK (by positivity))).trans_eq (by ring)
  refine ⟨hec.integrableOn_compact isCompact_Icc,?_⟩
  change (∫ s in 0..S, |err s|) ≤ 2*G*W*(E+Real.exp (-l*b)*(1+b))
  by_cases hSb : S ≤ b
  · apply (hPrefix S hS le_rfl hSb).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hbS : b ≤ S := (lt_of_not_ge hSb).le
    have hsub : Icc b S ⊆ Icc (0:ℝ) S := Icc_subset_Icc hb le_rfl
    have hMaj (s : ℝ) (hs : s ∈ Icc b S) : |err s| ≤ (2*G)*kernel s := by
      have ht := hsub hs
      have hwpos : 0 < weight a s := Real.exp_pos _
      have hdiff : |weight a s-Real.exp (-lam*s)| ≤ 2*Real.exp (-l*s) := by
        have hh := abs_sub (weight a s) (Real.exp (-lam*s))
        rw [abs_of_pos hwpos,abs_of_pos (Real.exp_pos _)] at hh
        linarith only [hh,hMax s ht,hComp s ht.1]
      change |(weight a s-Real.exp (-lam*s))*f s| ≤ _
      rw [abs_mul]
      exact (mul_le_mul hdiff (hGrowth s ht) (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [kernel]; ring)
    have hInt := intervalIntegral.integral_mono_on (μ:=volume) hbS ((hec.abs.mono hsub).intervalIntegrable_of_Icc hbS)
      ((hk.intervalIntegrable b S).const_mul (2*G)) hMaj
    rw [intervalIntegral.integral_const_mul] at hInt
    have hLate := hInt.trans (mul_le_mul_of_nonneg_left (tail hl hb hbS) (by positivity))
    have hFirst := (hec.abs.mono (Icc_subset_Icc le_rfl hbS)).intervalIntegrable_of_Icc (μ:=volume) hb
    rw [←intervalIntegral.integral_add_adjacent_intervals hFirst ((hec.abs.mono hsub).intervalIntegrable_of_Icc hbS)]
    exact (add_le_add (hPrefix b hb hbS le_rfl) hLate).trans_eq (by dsimp only [W]; ring)

open ReceiverShootingPhaseInterval SignedCoefficient

/-- The true outgoing orbit and the fixed source phase interval give a
signed lower bound for the forcing in the effective weight. The entrance
precedes the orbit, and the early rate and tail thresholds precede all
receiver scales, endpoints and phases. -/
theorem signed_model :
    ∃ sEnt > 0, ∀ {a₀ K C₀ : ℝ} (u : ℝ → VortexState), a₀ < 0 → 16 ≤ K → 0 < C₀ →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∃ r₀ > 0, ∃ η > 0, ∃ b₀ > 0, ∀ {r b S ψ : ℝ}, 0 < r → r ≤ r₀ → b₀ ≤ b → sEnt ≤ S →
      ψ ∈ Icc psiMinus psiPlus → ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 S) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lambda/2 ≤ a s) →
      (∀ s ∈ Icc (0:ℝ) (min b S), |∫ t in 0..s, a t-lambda| ≤ η) →
      let f := actualForcing u r ψ
      let value := ∫ t in 0..S, weight a t*f t
      IntervalIntegrable (fun t => weight a t*f t) volume 0 S ∧
      (∫ t in 0..S, |(weight a t-Real.exp (-lambda*t))*f t|) ≤ mStar/16 ∧
      |value-H ψ| ≤ mStar/8 ∧ 7*mStar/8 ≤ value ∧ value ≤ 1+mStar/8 := by
  obtain ⟨sEnt,hEnt,hModel⟩ := ReceiverShootingPhaseInterval.exists_auxiliary_entrance
  refine ⟨sEnt,hEnt,?_⟩
  intro a₀ K C₀ u ha₀ hK hC₀ hSrc
  obtain ⟨hOrbit,hA,hV,hU,hC,hR,hDir,hQuant,_⟩ := hSrc
  obtain ⟨r₁,hr₁,hIntegral⟩ := hModel u a₀ K ha₀ hK (fun t ht => (hOrbit t ht).2)
    (fun t ht => (hOrbit t ht).1) hA hV hU hC hR hDir
  let l := lambda/2
  let C := 2*C₀*(1/l+1/l^2)
  have hl : 0 < l := half_pos lambda_pos
  have hCpos : 0 < C := by dsimp only [C]; positivity
  let η := min 1 (mStar/(32*C))
  have hm := ReceiverShootingPhaseInterval.properties.1
  have hη : 0 < η := lt_min zero_lt_one (div_pos hm (by positivity))
  have hDecay : Tendsto (fun b : ℝ => Real.exp (-l*b)*(1+b)) atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 l hl
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 l hl
    simp only [Real.rpow_zero,Real.rpow_one,one_mul] at h0 h1
    simpa only [zero_add] using (h0.add h1).congr (fun b => by ring)
  obtain ⟨b₁,hTail⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds hη))
  refine ⟨min r₁ 1,lt_min hr₁ zero_lt_one,η,hη,max 1 b₁,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro r b S ψ hr hrmax hb hS hψ a ha hLower hEarly
  dsimp only
  let f := actualForcing u r ψ
  have hb0 : 0 ≤ b := (zero_le_one.trans (le_max_left _ _)).trans hb
  have hS0 := hEnt.le.trans hS
  have hf : ContinuousOn f (Icc (0:ℝ) S) :=
    (continuousOn_actualForcing ha₀ hr (fun t ht => (hOrbit t ht).2) ψ).mono Icc_subset_Ici_self
  have hGrowth (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : |f s| ≤ C₀*(1+s) := by
    have hNow := (hQuant r r hr hr ψ).2.2.2.2.2 s hs.1
    have hsr : r^2/r=r := by field_simp
    rw [hsr] at hNow
    exact hNow.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (by linarith only [hrmax.trans (min_le_right _ _)]) hC₀.le)
  obtain ⟨_,hDiff⟩ := compare lambda_pos hb0 hS0 hη.le (min_le_left _ _) hC₀.le a f ha hLower hf hGrowth hEarly
  have hE := hTail b ((le_max_right _ _).trans hb)
  have heSmall : 32*C*η ≤ mStar := by
    have he := (le_div_iff₀ (show 0 < 32*C by positivity)).mp (show η ≤ mStar/(32*C) from min_le_right _ _)
    linarith only [he]
  have hPaid : (∫ t in 0..S, |(weight a t-Real.exp (-lambda*t))*f t|) ≤ mStar/16 := by
    apply hDiff.trans
    change C*(η+Real.exp (-l*b)*(1+b)) ≤ mStar/16
    linarith only [mul_le_mul_of_nonneg_left (le_of_lt hE) hCpos.le,heSmall]
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds lambda_pos
  have hw := (hWeight (s0:=0) (r:=0) hS0 le_rfl le_rfl zero_le_one a ha hLower).1
  have hI : IntervalIntegrable (fun t => weight a t*f t) volume 0 S := (hw.mul hf).intervalIntegrable_of_Icc hS0
  obtain ⟨hRef,hSign,_,_⟩ := hIntegral ψ hψ r hr (hrmax.trans (min_le_left _ _)) S hS
  let value := ∫ t in 0..S, weight a t*f t
  let ref := ∫ t in 0..S, Real.exp (-lambda*t)*f t
  have hErr : |value-ref| ≤ mStar/16 := by
    dsimp only [value,ref]
    rw [←intervalIntegral.integral_sub hI hRef]
    change |∫ t in 0..S, weight a t*f t-Real.exp (-lambda*t)*f t| ≤ mStar/16
    simpa only [←sub_mul] using
      (intervalIntegral.abs_integral_le_integral_abs (f:=fun t => (weight a t-Real.exp (-lambda*t))*f t) hS0).trans hPaid
  have hSign' : |value-H ψ| ≤ mStar/8 :=
    (abs_sub_le value ref (H ψ)).trans ((add_le_add hErr hSign).trans_eq (by ring))
  obtain ⟨hLo,hHi⟩ := ReceiverShootingPhaseInterval.properties.2.2.2.2.2.2.2 ψ hψ
  refine ⟨hI,hPaid,hSign',?_,?_⟩
  · linarith only [(abs_le.mp hSign').1,hLo]
  · linarith only [(abs_le.mp hSign').2,hHi]

end EulerLean.Patch.ReceiverWeightReplacement
