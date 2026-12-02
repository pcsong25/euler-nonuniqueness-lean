import EulerLean.Patch.MaterialAdjacentLineFromTags
import EulerLean.Patch.WeightedUpperGradientEnvelope
import EulerLean.Patch.PhysicalUpperExpandingProjectionC1
import EulerLean.Vortex.ReceiverShootingPhaseInterval
import EulerLean.Scales.EarlyReceiverClock
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The source relative angle (5.1) uses the actual line at entry
and the quiet lifted phase at that same physical time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialReceiverSectionPhase
open Set Filter MeasureTheory Vortex Scales SignedMoment ReceiverCoefficient SignedCoefficient
open CurrentWeightedDifferenceIntegral SelectedCurrentAdjacentLineHelper

def line (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (k : ℕ) (t : ℝ) : Plane :=
  let c := fun j => SourceMeanCenter.mean (fun i : Fin 4 => TransportMoment.centroid (μ j i)) t
  c k-c (k+1)

def relative (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (k : ℕ) (te θ : ℝ) (φQ : ℝ → ℝ) : ℝ :=
  θ+φQ te+Real.pi/4-2*Complex.arg (line μ k te)

/-- The angle correction comes from the original disks and is paid
at the inherited physical age. -/
theorem at_entry {q L δ ap T te S : ℝ} {k N : ℕ} {Ω : ℝ → Plane → ℝ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (hte : 0 ≤ te) (hS : 0 ≤ S) (hδ : δ ≤ 1/64)
    (hLine : CurrentAdjacentData q L δ ap T te S k N Ω μ) :
    let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    line μ k te ≠ 0 ∧ |2*Complex.arg (line μ k te)| ≤
      3*C*(te/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k) := by
  let τ := tau q L k
  let gap := R L k-R L (k+1)
  let g := line μ k te
  let z := gap⁻¹ • g
  have hGap : 0 < gap := hLine.1.1
  have ht : (0:ℝ) ∈ Icc (-(te/τ)) S := ⟨neg_nonpos.mpr (div_nonneg hte (tau_pos q L _).le),hS⟩
  have hData := hLine.2.2.2 0 ht
  have hShift := hLine.1.2.2.2.2.2.2.2.1 0 ht
  simp only [mul_zero,add_zero] at hData hShift
  have hz : ‖z-1‖ ≤ 1/2 := hData.1.trans (by linarith only [hδ])
  have hg : g ≠ 0 := by
    intro h
    have hzlow : 1/2 ≤ ‖z‖ := hData.2
    simp only [z,h,smul_zero,norm_zero] at hzlow
    norm_num at hzlow
  have hAng : Complex.arg z=Complex.arg g := by
    dsimp only [z,Complex.real_smul]
    exact Complex.arg_real_mul _ (inv_pos.mpr hGap)
  have hLog := Complex.norm_log_one_add_half_le_self hz
  rw [add_sub_cancel] at hLog
  have hArg : |Complex.arg g| ≤ (3/2)*‖z-1‖ := by
    rw [←hAng,←Complex.log_im]
    exact (Complex.abs_im_le_norm _).trans hLog
  refine ⟨hg,?_⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  change ‖z-1‖ ≤ _ at hShift
  linarith only [hArg,hShift]

theorem forcing_periodic (u : ℝ → VortexState) (r s : ℝ) :
    Function.Periodic (fun ψ => actualForcing u r ψ s) Real.pi := by
  intro ψ
  have hPi : ((Circle.exp Real.pi : Circle) : Plane) = -1 := by rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  have hRot (x : Plane) : rotation (Circle.exp (ψ+Real.pi)) x = -rotation (Circle.exp ψ) x := by
    simp only [rotation_apply,Circle.exp_add,Circle.coe_mul,hPi,mul_neg_one,neg_mul]
  simp only [actualForcing,actualMoment,secondMoment,hRot,tensor_neg_left,tensor_neg_right,neg_neg]

theorem coefficient_periodic : Function.Periodic H Real.pi := by
  intro ψ
  rw [H,H,show 2*(ψ+Real.pi)=2*ψ+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]

/-- An integer change of representative leaves both the signed orbit
forcing and its limiting coefficient unchanged. -/
theorem at_mod_pi (u : ℝ → VortexState) (r φ ψ : ℝ) (k : ℤ)
    (hφ : φ=ψ+(k:ℝ)*Real.pi) : actualForcing u r φ=actualForcing u r ψ ∧ H φ=H ψ := by
  subst φ
  exact ⟨funext (fun s => (forcing_periodic u r s).int_mul k ψ),coefficient_periodic.int_mul k ψ⟩

private theorem leading_difference (ψ φ s : ℝ) (hs : 0 ≤ s) :
    |leadingForcing ψ s-leadingForcing φ s| ≤ 48*(Real.sqrt 2+1)*s*|ψ-φ| := by
  let x := 2*ψ-2*s
  let y := 2*φ-2*s
  have hxy : |x-y|=2*|ψ-φ| := by
    rw [show x-y=2*(ψ-φ) by dsimp only [x,y]; ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hc := Real.abs_cos_sub_cos_le x y
  have hi := Real.abs_sin_sub_sin_le x y
  have ht := abs_sub (Real.sqrt 2*(Real.cos x-Real.cos y)) (Real.sin x-Real.sin y)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  have hx : leadingForcing ψ s-leadingForcing φ s =
      24*s*(Real.sqrt 2*(Real.cos x-Real.cos y)-(Real.sin x-Real.sin y)) := by
    dsimp only [leadingForcing,x,y]; ring
  rw [hx,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 24*s)]
  exact (mul_le_mul_of_nonneg_left (ht.trans (add_le_add (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)) hi))
    (by positivity : 0 ≤ 24*s)).trans_eq (by rw [hxy]; ring)

/-- Changing from the nominal real axis to the actual entry angle
keeps the same signed orbit. No interior margin of the phase interval
is required. -/
theorem model_difference {K a₀ C₀ : ℝ} {u : ℝ → VortexState}
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (k : ℕ) (te θ : ℝ) (φQ : ℝ → ℝ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    |actualForcing u r (θ+φQ te+Real.pi/4) s-actualForcing u r (relative μ k te θ φQ) s| ≤
      2*C₀*r+48*(Real.sqrt 2+1)*s*|2*Complex.arg (line μ k te)| := by
  let ψ := θ+φQ te+Real.pi/4
  let φ := relative μ k te θ φQ
  have he (t : ℝ) : |actualForcing u r t s-leadingForcing t s| ≤ C₀*r := by
    have hh := (hSource.2.2.2.2.2.2.2.1 r r hr hr t).2.2.2.2.2 s hs
    simpa only [show r^2/r=r by field_simp] using hh.2.2.2.1
  have hdiff := leading_difference ψ φ s hs
  have hangle : ψ-φ=2*Complex.arg (line μ k te) := by dsimp only [ψ,φ,relative]; ring
  rw [hangle] at hdiff
  have hLast := he φ
  rw [abs_sub_comm] at hLast
  have hTri := (abs_sub_le (actualForcing u r ψ s) (leadingForcing ψ s) (actualForcing u r φ s)).trans
    (add_le_add (he ψ) ((abs_sub_le (leadingForcing ψ s) (leadingForcing φ s) _).trans (add_le_add hdiff hLast)))
  linarith only [hTri]

/-- On every physical receiver prefix the absolute price of the actual
entry angle can be integrated against the effective weight. -/
theorem weighted_difference {lam : ℝ} (hlam : 0 < lam) :
    ∃ W > 0, ∀ {q L δ ap T te S K a₀ C₀ : ℝ} {k N : ℕ} {Ω : ℝ → Plane → ℝ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState},
    a₀ < 0 → 0 ≤ C₀ → TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    0 ≤ te → 0 ≤ S → δ ≤ 1/64 → CurrentAdjacentData q L δ ap T te S k N Ω μ →
    ∀ θ : ℝ, ∀ φQ b : ℝ → ℝ, IntegrableOn b (Icc 0 S) →
    (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ b s) →
    let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    let r := timeRatio q L k
    WeightedPhysicalGradientTails.Weighted b (fun s =>
      |actualForcing u r (θ+φQ te+Real.pi/4) s-actualForcing u r (relative μ k te θ φQ) s|) S
      (W*(2*C₀*r+48*(Real.sqrt 2+1)*(3*C*(te/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k)))) := by
  obtain ⟨W,hW,hMoment⟩ := WeightedUpperGradientEnvelope.moment hlam 1
  refine ⟨W,hW,?_⟩
  intro q L δ ap T te S K a₀ C₀ k N Ω μ u ha hC₀ hSource hte hS hδ hLine θ φQ b hb hRate
  dsimp only
  let r := timeRatio q L k
  let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  let d := 3*C*(te/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k)
  let A := 2*C₀*r
  let B := 48*(Real.sqrt 2+1)*d
  let g := fun s => |actualForcing u r (θ+φQ te+Real.pi/4) s-actualForcing u r (relative μ k te θ φQ) s|
  have hr : 0 < r := timeRatio_pos q L k
  have hd : |2*Complex.arg (line μ k te)| ≤ d := (at_entry hte hS hδ hLine).2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hd₀ := (abs_nonneg _).trans hd
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hF (φ : ℝ) : ContinuousOn (actualForcing u r φ) (Icc (0:ℝ) S) :=
    (continuousOn_actualForcing ha hr (fun t ht => (hSource.1 t ht).2) φ).mono Icc_subset_Ici_self
  have hg : ContinuousOn g (Icc (0:ℝ) S) := ((hF _).sub (hF _)).abs
  have ⟨hw,hI,hWgt⟩ := hMoment hS b hb hRate
  simp only [pow_one] at hI hWgt
  have hGI : IntegrableOn (fun s => weight b s*g s) (Icc 0 S) :=
    (hw.mul hg).integrableOn_compact isCompact_Icc
  have hPoint (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
      weight b s*g s ≤ (A+B)*(weight b s*(1+s)) := by
    have hPt := model_difference hSource μ k te θ φQ hr hs.1
    have hErr := mul_le_mul_of_nonneg_left hd (mul_nonneg (show 0 ≤ 48*(Real.sqrt 2+1) by positivity) hs.1)
    have hgs : g s ≤ (A+B)*(1+s) := by
      change g s ≤ A+48*(Real.sqrt 2+1)*s*|2*Complex.arg (line μ k te)| at hPt
      calc
        g s ≤ A+48*(Real.sqrt 2+1)*s*d := hPt.trans (add_le_add le_rfl hErr)
        _ = A+B*s := by dsimp only [B]; ring
        _ ≤ (A+B)*(1+s) := by nlinarith only [hB,mul_nonneg hA hs.1]
    exact (mul_le_mul_of_nonneg_left hgs (show 0 ≤ weight b s from (Real.exp_pos _).le)).trans_eq (by ring)
  have hInt := intervalIntegral.integral_mono_on hS
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hGI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hI).const_mul (A+B)) hPoint
  rw [intervalIntegral.integral_const_mul] at hInt
  exact ⟨hg,hg.integrableOn_compact isCompact_Icc,hGI,hInt.trans ((mul_le_mul_of_nonneg_left hWgt
    (add_nonneg hA hB)).trans_eq (mul_comm _ _))⟩

open scoped Topology

/-- One scale pays the phase correction uniformly over every actual
line of centers admitted by the original finite elapsed schedule. -/
theorem on_schedule {lam q ap C₀ Csched tol : ℝ} (hlam : 0 < lam) (hq : 3 ≤ q)
    (hap : 0 < ap) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Csched) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ {k N : ℕ} {te S T δ K a₀ : ℝ} {Ω : ℝ → Plane → ℝ}
      {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState},
      a₀ < 0 → TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
      0 ≤ te → 0 ≤ S → δ ≤ 1/64 →
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      CurrentAdjacentData q L δ ap T te S k N Ω μ →
      ∀ θ : ℝ, ∀ φQ b : ℝ → ℝ, IntegrableOn b (Icc 0 S) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ b s) →
      WeightedPhysicalGradientTails.Weighted b (fun s =>
        |actualForcing u (timeRatio q L k) (θ+φQ te+Real.pi/4) s-
          actualForcing u (timeRatio q L k) (relative μ k te θ φQ) s|) S tol := by
  obtain ⟨W,hW,hCompare⟩ := weighted_difference hlam
  let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  let P := W*(48*(Real.sqrt 2+1))*(3*C)
  have hP : 0 ≤ P := by dsimp only [P,C]; positivity
  have hExp : Tendsto (fun L : ℝ => Real.exp (-(alpha q)*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (alpha q) (alpha_pos hq)
  have hSmall := (hExp.const_mul (W*2*C₀))
  simp only [mul_zero] at hSmall
  filter_upwards [hSmall.eventually (gt_mem_nhds (half_pos htol)),
    EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one (by norm_num) hP (half_pos htol) 0 0,
    SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one] with L hRatio hLineCost hClock
  intro k N te S T δ K a₀ Ω μ u ha hSource hte hS hδ hSchedule hLine θ φQ b hb hRate
  obtain ⟨hg,hI,hWI,hBd⟩ := hCompare ha hC₀ hSource hte hS hδ hLine θ φQ b hb hRate
  have hL := L_pos_of_log_eight_le hClock.1
  have hr : timeRatio q L k ≤ Real.exp (-(alpha q)*L) := by
    rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (mul_nonneg hL.le (alpha_pos hq).le) (Nat.cast_nonneg (α:=ℝ) k)])
  have hFirst := (mul_le_mul_of_nonneg_left hr (show 0 ≤ W*2*C₀ by positivity)).trans hRatio.le
  have hPay := (hLineCost k).2.1.trans (hLineCost k).2.2
  simp only [pow_zero,mul_one,zero_mul,Real.exp_zero] at hPay
  have hp : positionRatio q L k ≤ (D q L k)⁻¹ := by
    rw [D_eq_one_sub_radialRatio_div,inv_div,le_div_iff₀ (sub_pos.mpr (radialRatio_lt_one hL k))]
    exact mul_le_of_le_one_right (positionRatio_pos q L k).le (sub_le_self _ (radialRatio_pos L k).le)
  let base := tau q L k*h L^beta q+positionRatio q L k
  have hBase : 0 ≤ base := add_nonneg (mul_nonneg (tau_pos q L _).le (Real.rpow_nonneg (h_pos L).le _)) (positionRatio_pos _ _ _).le
  have hBase' : base ≤ epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹ := by
    dsimp only [base,ReferenceBox.width]
    linarith only [hp,(epsilon_pos hL q k).le,sq_nonneg (eta q L k)]
  have hAge := (hClock.2.2 k (k+1) N (Nat.lt_succ_self k) te hte hSchedule).le
  have hSecond := (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hBase hAge).trans hBase') hP).trans hPay
  refine ⟨hg,hI,hWI,hBd.trans ?_⟩
  change W*(2*C₀*timeRatio q L k+48*(Real.sqrt 2+1)*(3*C*(te/tau q L k)*base)) ≤ tol
  calc
    _ = W*2*C₀*timeRatio q L k+P*(te/tau q L k*base) := by dsimp only [P]; ring
    _ ≤ tol := by linarith only [hFirst,hSecond]

end EulerLean.Patch.MaterialReceiverSectionPhase
