import EulerLean.Patch.ReceiverPolynomialCutoff
import EulerLean.Patch.ReferenceChartUpperGradientProjection
import EulerLean.Vortex.ReceiverLeading

/-! Early and late replacement of the actual affine expanding projection
by its rigid receiver value, printed pp. 57–58. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverAffineChartReplacement
open Set Filter MeasureTheory Vortex Scales FullChartSmooth SignedMoment KernelGradient ReceiverCoefficient
open PhysicalUpperExpandingProjectionC1 ReferenceChartUpperGradientProjection CurrentWeightedDifferenceIntegral
open scoped Topology

/-- The same chart constant controls the ordinary Lipschitz estimate
and the absolute bound for arbitrary real lifted angles. -/
theorem bounds : ∃ C > 0, ∀ p q : Parameters, p.1 ∈ smallSaddleBox → q.1 ∈ smallSaddleBox →
    ‖p.2.2‖ ≤ 1/16 → ‖q.2.2‖ ≤ 1/16 → ∀ G H : Plane →L[ℝ] Plane,
    |affineU p G-affineU q H| ≤ C*(‖G‖*‖p-q‖+‖G-H‖) ∧
    |affineU p G-affineU q G| ≤ C*‖G‖*min ‖p-q‖ 2 := by
  obtain ⟨C,hC,hCompare⟩ := SourceShapeProjection.exists_bound
  have hLinear (p q : Parameters) (G H : Plane →L[ℝ] Plane) (hp : p.1 ∈ smallSaddleBox)
      (hq : q.1 ∈ smallSaddleBox) (hpξ : ‖p.2.2‖ ≤ 1/16) (hqξ : ‖q.2.2‖ ≤ 1/16) :
      |affineU p G-affineU q H| ≤ C*(‖G‖*‖p-q‖+‖G-H‖) := by
    have hNorm (F : Plane →L[ℝ] Plane) (x : Plane) (_hx : x ∈ Metric.closedBall (0:Plane) 2) :
        ‖fderiv ℝ (fun y => F y) x‖ ≤ ‖F‖ := by rw [F.hasFDerivAt.fderiv]
    have h := hCompare p q (fun x => G x) (fun x => H x) ‖G‖ ‖G-H‖ hp hq hpξ hqξ
      (fun _ _ => G.differentiableAt) (hNorm G) (fun _ _ => (G-H).differentiableAt) (hNorm (G-H))
    let v := SourceShapeProjection.projected p (fun x => G x)-SourceShapeProjection.projected q (fun x => H x)
    exact (((norm_fst_le v.2).trans (norm_snd_le v)).trans h : ‖v.2.1‖ ≤ _)
  have hAbs (p : Parameters) (G : Plane →L[ℝ] Plane) (hp : p.1 ∈ smallSaddleBox) (hpξ : ‖p.2.2‖ ≤ 1/16) :
      |affineU p G| ≤ C*‖G‖ := by
    have h := hLinear p p G 0 hp hp hpξ hpξ
    have hz : affineU p 0=0 := by
      apply congrArg (fun z : SourceShapeProjection.Shape => z.2.1) (SourceShapeProjection.projected_constant p 0)
    simpa only [hz,sub_self,norm_zero,mul_zero,zero_add,sub_zero] using h
  refine ⟨C,hC,?_⟩
  intro p q hp hq hpξ hqξ G H
  refine ⟨hLinear p q G H hp hq hpξ hqξ,?_⟩
  rw [mul_min_of_nonneg _ _ (mul_nonneg hC.le (norm_nonneg G))]
  apply le_min
  · simpa only [sub_self,norm_zero,add_zero,mul_assoc] using hLinear p q G G hp hq hpξ hqξ
  · exact (abs_sub _ _).trans ((add_le_add (hAbs p G hp hpξ) (hAbs q G hq hqξ)).trans_eq (by ring))

/-- The value varies continuously with the true lifted chart path and
the material operator on any closed interval. -/
theorem continuous_affine {J : Set ℝ} {p : ℝ → Parameters} {G : ℝ → Plane →L[ℝ] Plane}
    (hp : ContinuousOn p J) (hG : ContinuousOn G J)
    (hBox : ∀ t ∈ J, (p t).1 ∈ smallSaddleBox ∧ ‖(p t).2.2‖ ≤ 1/16) :
    ContinuousOn (fun t => affineU (p t) (G t)) J := by
  obtain ⟨C,_,hB⟩ := bounds
  intro t ht
  have hdP : Tendsto (fun s => ‖p t-p s‖) (𝓝[J] t) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => p t) (𝓝[J] t) (𝓝 (p t))).sub (hp t ht)).norm
  have hdG : Tendsto (fun s => ‖G t-G s‖) (𝓝[J] t) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => G t) (𝓝[J] t) (𝓝 (G t))).sub (hG t ht)).norm
  have hMajor := ((hdP.const_mul ‖G t‖).add hdG).const_mul C
  simp only [mul_zero,zero_add] at hMajor
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hMajor
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (hB (p t) (p s) (hBox t ht).1 (hBox s hs).1 (hBox t ht).2 (hBox s hs).2 (G t) (G s)).1

/-- The norm of the genuine signed quadrupole grows at most linearly.
Its leading operator has exact norm 12s at every donor angle. -/
theorem model_bound {K a C₀ r s : ℝ} {u : ℝ → VortexState}
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (hr : 0 < r) (hs : 0 ≤ s) (θ : ℝ) :
    ‖B (actualMoment u r θ s)‖ ≤ 6*C₀*r+12*s := by
  let e : Plane := rotation (Circle.exp θ) 1
  let T := actualMoment u r θ s
  let S := (2*s) • modeTensor e
  have hRem := ((hSource.2.2.2.2.2.2.2.1 r r hr hr θ).2.2.2.2.2 s hs).2.2.1
  rw [show r^2/r=r by field_simp] at hRem
  have hDiff := (norm_B_le (T-S)).trans (mul_le_mul_of_nonneg_left hRem (by norm_num : (0:ℝ) ≤ 6))
  rw [B_sub] at hDiff
  have he : ‖e‖=1 := by simp [e]
  have hMode : ‖B (modeTensor e)‖=6 := by
    rw [B_modeTensor,norm_antiLinear,norm_mul,norm_pow,norm_star,he]
    norm_num
  have hLead : ‖B S‖=12*s := by
    dsimp only [S]
    rw [B_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*s),hMode]
    ring
  have hT := norm_add_le (B T-B S) (B S)
  rw [sub_add_cancel,hLead] at hT
  exact hT.trans (by linarith only [hDiff])

/-- Absolute replacement error in projecting the actual signed model
tensor along a varying receiver chart instead of the rigid rotation. -/
def error (u : ℝ → VortexState) (r θ φ₀ : ℝ) (p : ℝ → Parameters) (s : ℝ) : ℝ :=
  |affineU (p s) (B (actualMoment u r θ s))-actualForcing u r (θ+φ₀+Real.pi/4) s|

/-- On the early interval only, the chart distance uses the exponential
comparison from the upper stop. The late bound is independent of the
distance between the real lifted angles. -/
theorem on_hierarchy {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∃ W > 0, ∀ {q K a₀ C₀ M c A tol : ℝ} (u : ℝ → VortexState),
    3 ≤ q → a₀ < 0 → 0 ≤ C₀ → TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    0 < c → M*c ≤ 1/4 → 0 ≤ A → 0 < tol → ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ k : ℕ,
      let X := Real.log (D q L k)
      let b := c*X
      let base := epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹
      let G := C*(6*C₀+12)
      let early := 4*(W*(G*A))*(1+b)^j*Real.exp (-X/4)
      let late := W*(2*G)*Real.exp (-(lam/2*c)*X)*(1+b)
      ∀ S ≥ 0, ∀ θ φ₀ : ℝ, ∀ p : ℝ → Parameters, ContinuousOn p (Icc (0:ℝ) S) →
      (∀ s ∈ Icc (0:ℝ) S, (p s).1 ∈ smallSaddleBox ∧ ‖(p s).2.2‖ ≤ 1/16) →
      (∀ s ∈ Icc (0:ℝ) (min b S), ‖p s-reference φ₀ s‖ ≤ A*(1+b)^j*Real.exp (M*b)*base) →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 S) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) →
      WeightedPhysicalGradientTails.Weighted a (error u (timeRatio q L k) θ φ₀ p) S (early+late) ∧ early+late ≤ tol := by
  obtain ⟨C,hC,hCompare⟩ := bounds
  obtain ⟨W,hW,hClock⟩ := ReceiverPolynomialCutoff.on_hierarchy hlam 1
  refine ⟨C,hC,W,hW,?_⟩
  intro q K a₀ C₀ M c A tol u hq ha hC₀ hSource hc hMc hA ht j
  let G := C*(6*C₀+12)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  filter_upwards [hClock hq hc hMc (mul_nonneg hG hA) (show 0 ≤ 2*G by positivity) ht j,
    eventually_gt_atTop (0:ℝ)] with L hCut hL
  intro k
  dsimp only
  intro S hS θ φ₀ p hp hBox hEarly a hInt hRate
  let r := timeRatio q L k
  let M₀ := fun s => B (actualMoment u r θ s)
  have hr : 0 < r := timeRatio_pos q L k
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    rw [timeRatio_eq_radialRatio_rpow]
    exact Real.rpow_le_one (radialRatio_pos L _).le (radialRatio_lt_one hL _).le (alpha_pos hq).le
  have hM₀ : ContinuousOn M₀ (Icc (0:ℝ) S) := by
    have hM := MaterialLineQuadrupole.moment_continuous (S:=S) ha hr hSource θ
    dsimp only [M₀]
    simp_rw [B_eq_antiLinear]
    exact KernelGradientCancellation.continuous_antiLinear.comp_continuousOn
      (((hM.clm_apply continuousOn_const).add ((hM.clm_apply continuousOn_const).const_mul Complex.I)).star.const_mul (-3*Complex.I))
  have hF := (continuousOn_actualForcing ha hr (fun t hw => (hSource.1 t hw).2) (θ+φ₀+Real.pi/4)).mono
    (show Icc (0:ℝ) S ⊆ Ici 0 from fun _ hs => hs.1)
  have hg : ContinuousOn (error u r θ φ₀ p) (Icc (0:ℝ) S) := ((continuous_affine hp hM₀ hBox).sub hF).abs
  have hPt (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
      error u r θ φ₀ p s ≤ G*(1+s)*min ‖p s-reference φ₀ s‖ 2 := by
    have href : (reference φ₀ s).1 ∈ smallSaddleBox := by norm_num [reference,smallSaddleBox]
    have hrefξ : ‖(reference φ₀ s).2.2‖ ≤ 1/16 := by norm_num [reference]
    have hRaw := (hCompare (p s) (reference φ₀ s) (hBox s hs).1 href (hBox s hs).2 hrefξ (M₀ s) (M₀ s)).2
    have hMag := model_bound hSource hr hs.1 θ
    have hMr : ‖M₀ s‖ ≤ (6*C₀+12)*(1+s) := by
      have hSmall := mul_le_of_le_one_right (show 0 ≤ 6*C₀ by positivity) hr1
      change ‖M₀ s‖ ≤ 6*C₀*r+12*s at hMag
      nlinarith only [hMag,hSmall,mul_nonneg hC₀ hs.1]
    have hmin : 0 ≤ min ‖p s-reference φ₀ s‖ 2 := le_min (norm_nonneg _) (by norm_num)
    dsimp only [error]
    rw [←rigid_model u r θ φ₀ s]
    exact hRaw.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMr hC.le) hmin).trans_eq (by dsimp only [G]; ring))
  have hCutoff := hCut k S hS a (error u r θ φ₀ p) hInt hRate hg
  simp only [pow_one] at hCutoff
  apply hCutoff
  · intro s hs
    have h := hPt s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
    exact h.trans ((mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hEarly s hs))
      (mul_nonneg hG (by linarith only [hs.1]))).trans_eq (by ring))
  · intro s hs
    exact (hPt s hs).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg hG (by linarith only [hs.1]))).trans_eq (by ring))

end EulerLean.Patch.ReceiverAffineChartReplacement
