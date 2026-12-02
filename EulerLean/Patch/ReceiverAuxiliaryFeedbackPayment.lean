import EulerLean.Patch.ReceiverFineFeedbackPayment
import EulerLean.Patch.ReceiverImpulseWeightedIntegral

/-! Uniform payment for the scaled impulse and coarser maximum on the
later common receiver prefix, printed pp. 55–57. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverAuxiliaryFeedbackPayment
open Set Filter MeasureTheory Euler Vortex Scales ReceiverMaterialSupremum
open ReceiverImpulseWeightedIntegral ReceiverFineFeedbackPayment
open HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace

/-- At the outermost receiver the coarser maximum is identically zero. -/
theorem empty_coarse (q L κ Λ te S : ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (0+1) → Fin 2 → ℝ → ℝ) (G : Fin 0 → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (a : ℝ → ℝ) (hS : 0 ≤ S) : (components q L κ Λ te S 0 μ Φ G a).coarse=0 := by
  have hE (t : ℝ) : coordinateMaximum q L κ Λ μ 0 Φ G t=0 := by simp [coordinateMaximum]
  simp [components,weightedNorm,hE,(nonempty_Icc.mpr hS)]

/-- The scheduled age pays the squared position ratio. On the same
scale the geometric widths and every nonempty coarser time ratio have
any prescribed bound, uniformly in the active receiver. -/
theorem native_margins {q Cs tol : ℝ} (hq : 3 ≤ q) (hCs : 0 ≤ Cs) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, Real.log 8 ≤ L ∧ ∀ n : ℕ, ∀ H : ℝ, 0 ≤ H → H ≤ Cs*(1+ell q L n) →
    (positionRatio q L n)^2*H ≤ 1 ∧ tau q L n*h L^beta q ≤ tol ∧
      (positionRatio q L n)^2 ≤ tol ∧ (0 < n → tau q L n/tau q L (n-1) ≤ tol) := by
  have hC : 0 < Cs+1 := by linarith
  filter_upwards [eventually_ge_atTop (Real.log 8),ReceiverComparisonMargins.comparison hq htol 0,
    ReceiverComparisonMargins.comparison hq (one_div_pos.mpr hC) 1,
    ReceiverComparisonMargins.adjacent hq htol 0] with L hL hSmall hClock hRatio
  refine ⟨hL,?_⟩
  intro n H hH hTime
  let p := positionRatio q L n
  let A := tau q L n*h L^beta q
  have hℓ := ell_nonneg hq hL n
  have hw : 0 ≤ ReferenceBox.width q L n :=
    add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hA : A ≤ ReferenceBox.width q L n := le_add_of_nonneg_right (sq_nonneg _)
  have hV := div_nonneg (sq_nonneg (eta q L n)) (epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hTot : p^2 ≤ ReferenceBox.width q L n+p^2+(eta q L n)^2/epsilon q L n :=
    (le_add_of_nonneg_left hw).trans (le_add_of_nonneg_right hV)
  have hd := hSmall n
  rw [pow_zero,one_mul] at hd
  have hCl := hClock n
  rw [pow_one] at hCl
  have hh := (le_div_iff₀ hC).mp ((mul_le_mul_of_nonneg_left hTot (add_nonneg zero_le_one hℓ)).trans hCl)
  have hSq := mul_le_mul_of_nonneg_left hTime (sq_nonneg p)
  have hZero := mul_nonneg (add_nonneg zero_le_one hℓ) (sq_nonneg p)
  refine ⟨by nlinarith only [hh,hSq,hZero],by linarith only [hd,hA,hV,sq_nonneg p],hTot.trans hd,?_⟩
  intro hn
  have hr := hRatio (n-1) n (by omega)
  simpa only [pow_zero,one_mul,timeRatio,show n-1+1=n by omega] using hr

/-- The two costs of the actual impulse integral are paid independently.
The feedback tends to zero uniformly and the source has the full
variance plus transmitted-signal size under the unit impulse stop. -/
theorem impulse {q Cy evt Cc Cv E : ℝ} (hq : 3 ≤ q) (hy : 0 ≤ Cy) (hev : 0 ≤ evt)
    (hc : 0 ≤ Cc) (hv : 0 ≤ Cv) (hE : 0 ≤ E) :
    ∃ B ≥ (1:ℝ), ∀ Cs ≥ (0:ℝ), ∀ tol > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
    ∀ H X : ℝ, 0 ≤ H → H ≤ Cs*(1+ell q L n) → X ≤ 1 → ∀ v : Components,
    impulseFeedback (tau q L n*h L^beta q) (positionRatio q L n) Cy evt Cc H
      v.impulse (v.chart (positionRatio q L n)) v.coarse ≤ tol*total v ∧
    impulseSource (positionRatio q L n) evt Cv H (eta q L n) X (E*epsilon q L n) ≤
      B*(epsilon q L n+(eta q L n)^2) := by
  let K := 32+135168*(5+4*Cy)*evt+(368640+12288*Cy)+2048*Cc
  have hK : 0 < K := by dsimp only [K]; positivity
  let B := 1+(65+evt)*E+2048*Cv
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith only [mul_nonneg (show 0 ≤ 65+evt by positivity) hE,hv]
  refine ⟨B,hB,?_⟩
  intro Cs hCs tol htol
  filter_upwards [native_margins hq hCs (div_pos htol hK)] with L hg
  intro n H X hH hTime hX v
  let p := positionRatio q L n
  let A := tau q L n*h L^beta q
  have hp := (positionRatio_pos q L n).le
  have hp₁ : p ≤ 1 := (positionRatio_le_one_eighth hq hg.1 n).trans (by norm_num)
  have hA : 0 ≤ A := mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hε := (epsilon_pos (L_pos_of_log_eight_le hg.1) q n).le
  have hη := sq_nonneg (eta q L n)
  obtain ⟨hH₁,hA₁,_,_⟩ := hg.2 n H hH hTime
  obtain ⟨hI,hF,hC⟩ := component_le hp hp₁ v
  have hT := v.impulse.coe_nonneg.trans hI
  let b := 135168*(5+4*Cy)*evt
  let d := 368640+12288*Cy
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hMid : 135168*A*(5+4*Cy)*evt*p^2*H+d*A ≤ b*A+d*A := by
    have h := mul_le_mul_of_nonneg_left hH₁ (mul_nonneg hb hA)
    change b*A*(p^2*H) ≤ b*A*1 at h
    dsimp only [b] at h ⊢
    linarith only [h]
  have hi := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 32*A)
  have he := mul_le_mul hMid hC v.coarse.coe_nonneg (add_nonneg (mul_nonneg hb hA) (mul_nonneg hd hA))
  have hf := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2048*Cc*A)
  have hFactor := (le_div_iff₀ hK).mp hA₁
  have hAll : K*A*total v ≤ tol*total v := mul_le_mul_of_nonneg_right ((mul_comm K A).trans_le hFactor) hT
  constructor
  · change 32*A*(v.impulse:ℝ)+(135168*A*(5+4*Cy)*evt*p^2*H+d*A)*(v.coarse:ℝ)+2048*Cc*A*(v.chart p:ℝ) ≤ _
    dsimp only [b,d,K] at he hAll ⊢
    linarith only [hi,he,hf,hAll]
  · have hvH := mul_le_mul_of_nonneg_left hH₁ hev
    have hBase : X+evt*p^2*H+64 ≤ 65+evt := by linarith only [hX,hvH]
    have h1 := mul_le_mul_of_nonneg_left hBase (mul_nonneg hE hε)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp hp₁ (n:=2)) (by positivity : 0 ≤ 2048*Cv*(eta q L n)^2)
    have h3 : (65+evt)*E ≤ B := by dsimp only [B]; linarith only [hv]
    have h4 : 2048*Cv ≤ B := by dsimp only [B]; linarith only [mul_nonneg (show 0 ≤ 65+evt by positivity) hE]
    dsimp only [impulseSource]
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 hε,mul_le_mul_of_nonneg_right h4 hη]

/-- The sharp cubic fine and quadratic impulse coefficients are paid
together with the slower time ratio. The coarser term vanishes for
the empty maximum when the receiver is the outermost index. -/
theorem coarse {q C F : ℝ} (hq : 3 ≤ q) (hC : 0 ≤ C) (hF : 0 ≤ F)
    {tol : ℝ} (htol : 0 < tol) : ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, ∀ v : Components,
    (n=0 → v.coarse=0) →
    C*(tau q L n/tau q L (n-1)+tau q L n*h L^beta q)*v.coarse+
      F*(positionRatio q L n)^3*(v.chart (positionRatio q L n):ℝ)+8*(positionRatio q L n)^2*v.impulse ≤ tol*total v := by
  let K := 2*C+F+9
  have hK : 0 < K := by dsimp only [K]; positivity
  let d := tol/K
  have hd : 0 < d := div_pos htol hK
  filter_upwards [native_margins (Cs:=0) hq le_rfl hd] with L hg
  intro n v hEmpty
  let p := positionRatio q L n
  let A := tau q L n*h L^beta q
  have hp := (positionRatio_pos q L n).le
  have hp₁ : p ≤ 1 := (positionRatio_le_one_eighth hq hg.1 n).trans (by norm_num)
  have ⟨_,hA,hp₂,hT⟩ := hg.2 n 0 le_rfl (by simp)
  obtain ⟨hXi,hFC,hE⟩ := component_le hp hp₁ v
  have hz := v.impulse.coe_nonneg.trans hXi
  have hFb : C*(tau q L n/tau q L (n-1)+A)*(v.coarse:ℝ) ≤ (2*C*d)*total v := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hEmpty hn,NNReal.coe_zero,mul_zero]
      positivity
    · have hCoef := mul_le_mul_of_nonneg_left (add_le_add (hT hn) hA) hC
      exact (mul_le_mul hCoef hE v.coarse.coe_nonneg (mul_nonneg hC (add_nonneg hd.le hd.le))).trans_eq (by ring)
  have hp₃ : p^3 ≤ d := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg p) hp₁).trans hp₂
  have hFine := mul_le_mul (mul_le_mul_of_nonneg_left hp₃ hF) hFC (v.chart p).coe_nonneg (mul_nonneg hF hd.le)
  have hImp := mul_le_mul (mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ (8:ℝ) by norm_num)) hXi
    v.impulse.coe_nonneg (by positivity)
  have hKd : K*d=tol := mul_div_cancel₀ _ hK.ne'
  have hK₁ : (2*C+F+8)*d ≤ tol := by dsimp only [K] at hKd; nlinarith only [hKd,hd]
  change C*(tau q L n/tau q L (n-1)+A)*(v.coarse:ℝ)+F*p^3*(v.chart p:ℝ)+8*p^2*(v.impulse:ℝ) ≤ _
  nlinarith only [hFb,hFine,hImp,mul_le_mul_of_nonneg_right hK₁ hz]

end EulerLean.Patch.ReceiverAuxiliaryFeedbackPayment
