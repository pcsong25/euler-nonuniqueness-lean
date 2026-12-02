import EulerLean.Euler.RieszGradientKernel
import EulerLean.Euler.CalderonZygmundDecomposition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Genuine exterior L1 control of actual Calderon-Zygmund bad pieces

The arbitrary real L2 operator is the previously constructed physical
`RieszGradientL2.operator`. For an actual L1/L2 scalar b, actual zero mean,
and an AE carrier in a ball B(c,R), its actual output belongs to L1 outside
B(c,2R), with integral norm at most `10*pi*integral |b|`.

The explicit physical-gradient difference estimate and genuine exterior
inverse-cube polar integral give an L1 majorant with integral 10*pi. The
weighted TWO-variable operator density is proved absolutely integrable
before Fubini is used. Genuine zero mean cancels the constant operator
inside already integrable rows. The rough L2 off-source formula identifies
the actual output, a.e.; no smoothness of the bad input is assumed.

For the actual half-open stopping squares, concrete centers and side lengths
are defined, and their carriers lie in the proved containing balls. The
finite expanded ball cover has finite measure BEFORE real-valued measure
conversion and volume at most `4*pi*sum cube volumes`. Each concrete bad
piece from `CalderonZygmundDecomposition` satisfies the estimate. The actual
finite sum and actual L2 image of `totalBad` are identified on a COMMON
conull set for that finite family, yielding exterior integral norm at most
`20*pi*integral |f|`. No uncountable intersection of conull sets is used.

These are cancellation/exterior estimates, not yet a weak-type (1,1),
general-q, interpolation, rough physical-derivative or pressure theorem.
The origin term of the full operator is retained through its established
physical smooth-core identification; the kernel formula is used only
outside the actual bad source carrier.
-/

noncomputable section
namespace EulerLean.Euler.CalderonZygmundBadExterior
open Set Filter MeasureTheory Measure Metric KernelGradient
open scoped ENNReal Topology
def exterior (c : Plane) (R : ℝ) : Set Plane := {x | 2 * R < ‖x - c‖}
def majorant (c : Plane) (R : ℝ) (x : Plane) : ℝ := (10 * R) * (‖x - c‖ ^ 3)⁻¹

theorem measurableSet_exterior (c : Plane) (R : ℝ) : MeasurableSet (exterior c R) :=
  ((measurable_id.sub_const c).norm) measurableSet_Ioi

theorem integrable_and_integral_majorant (c : Plane) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (majorant c R) (exterior c R) volume ∧
      (∫ x in exterior c R, majorant c R x) = 10 * Real.pi := by
  have hS : 0 < 2 * R := by positivity
  have hrad := KernelHormander.integral_norm_inv_cube_exterior hS
  have hM : MeasurePreserving (fun x : Plane => x - c)
      (volume.restrict (exterior c R)) (volume.restrict {x : Plane | 2 * R < ‖x‖}) := by
    have hsub : MeasurePreserving (fun x : Plane => x - c) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Plane) (-c)
    exact hsub.restrict_preimage (s := {x : Plane | 2 * R < ‖x‖}) (measurable_norm measurableSet_Ioi)
  have hi : IntegrableOn (fun x : Plane => (‖x - c‖ ^ 3)⁻¹) (exterior c R) volume :=
    hM.integrable_comp_of_integrable hrad.1
  refine ⟨hi.const_mul _, ?_⟩
  change (∫ x in exterior c R, (10 * R) * (‖x - c‖ ^ 3)⁻¹) = _
  have he := hM.integral_comp (Homeomorph.subRight c).measurableEmbedding (fun y : Plane => (‖y‖ ^ 3)⁻¹)
  rw [integral_const_mul, he, hrad.2]
  field_simp [hR.ne']

theorem norm_difference_le {c x y : Plane} {R : ℝ} (hy : ‖y - c‖ ≤ R)
    (hx : x ∈ exterior c R) :
    ‖gradient (x - y) - gradient (x - c)‖ ≤ majorant c R x := by
  have hxy : 2 * ‖y - c‖ < ‖x - c‖ := (by gcongr : 2 * ‖y - c‖ ≤ 2 * R).trans_lt hx
  have he : x - y = (x - c) - (y - c) := by abel
  rw [he]
  calc
    _ ≤ 10 * ‖y - c‖ / ‖x - c‖ ^ 3 := KernelHormander.norm_gradient_sub_le hxy
    _ ≤ 10 * R / ‖x - c‖ ^ 3 := by gcongr
    _ = majorant c R x := by rw [majorant, div_eq_mul_inv]

def differenceDensity (b : Plane → ℝ) (c : Plane) (p : Plane × Plane) : Plane →L[ℝ] Plane :=
  b p.2 • (gradient (p.1 - p.2) - gradient (p.1 - c))

theorem integrable_differenceDensity {b : Plane → ℝ} (hb : Integrable b volume)
    {c : Plane} {R : ℝ} (hR : 0 < R)
    (hs : ∀ᵐ y ∂volume, y ∉ closedBall c R → b y = 0) :
    Integrable (differenceDensity b c) ((volume.restrict (exterior c R)).prod volume) ∧
      (∫ p : Plane × Plane, ‖differenceDensity b c p‖
        ∂(volume.restrict (exterior c R)).prod volume) ≤
        (10 * Real.pi) * ∫ y : Plane, ‖b y‖ := by
  have hB := (integrable_and_integral_majorant c hR).1
  have hmajor := hB.mul_prod hb.norm
  have hm : AEStronglyMeasurable (differenceDensity b c)
      ((volume.restrict (exterior c R)).prod volume) :=
    hb.aestronglyMeasurable.comp_snd.smul
      (((KernelGradientCancellation.measurable_gradient.comp (measurable_fst.sub measurable_snd)).sub
        (KernelGradientCancellation.measurable_gradient.comp (measurable_fst.sub_const c))).aestronglyMeasurable)
  have hbound : ∀ᵐ p : Plane × Plane ∂(volume.restrict (exterior c R)).prod volume,
      ‖differenceDensity b c p‖ ≤ majorant c R p.1 * ‖b p.2‖ := by
    filter_upwards [quasiMeasurePreserving_snd.ae hs,
      quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_exterior c R))] with p hp hpE
    by_cases hpB : p.2 ∈ closedBall c R
    · rw [differenceDensity, norm_smul]
      rw [mem_closedBall, dist_eq_norm] at hpB
      exact (mul_le_mul_of_nonneg_left (norm_difference_le hpB hpE) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [differenceDensity, hp hpB, zero_smul ℝ (gradient (p.1 - p.2) - gradient (p.1 - c)),
        norm_zero, mul_zero, le_refl]
  have hF := hmajor.mono' hm hbound
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ p : Plane × Plane, majorant c R p.1 * ‖b p.2‖
        ∂(volume.restrict (exterior c R)).prod volume := integral_mono_ae hF.norm hmajor hbound
    _ = (∫ x in exterior c R, majorant c R x) * ∫ y : Plane, ‖b y‖ := by
      rw [integral_prod _ hmajor]
      simp_rw [integral_const_mul]
      exact integral_mul_const _ _
    _ = _ := by rw [(integrable_and_integral_majorant c hR).2]

theorem kernel_cancellation {b : Plane → ℝ} (hb : Integrable b volume)
    (hz : (∫ y : Plane, b y) = 0) (c x : Plane)
    (hi : Integrable (fun y : Plane => b y • gradient (x - y)) volume) :
    Integrable (fun y : Plane => b y • (gradient (x - y) - gradient (x - c))) volume ∧
      (∫ y : Plane, b y • gradient (x - y)) =
        ∫ y : Plane, b y • (gradient (x - y) - gradient (x - c)) := by
  have hc := hb.smul_const (gradient (x - c))
  have he : (fun y : Plane => b y • (gradient (x - y) - gradient (x - c))) =
      (fun y : Plane => b y • gradient (x - y) - b y • gradient (x - c)) := by
    funext y
    ext v
    simp only [_root_.smul_apply, _root_.sub_apply, smul_sub]
  refine ⟨by rw [he]; exact hi.sub hc, ?_⟩
  rw [he, integral_sub hi hc, integral_smul_const, hz, zero_smul ℝ (gradient (x - c)), sub_zero]

theorem integrable_and_integral_bad_exterior {b : Plane → ℝ} (hb1 : Integrable b volume)
    (hb2 : MemLp b 2 volume) (hz : (∫ y : Plane, b y) = 0)
    {c : Plane} {R : ℝ} (hR : 0 < R)
    (hs : ∀ᵐ y ∂volume, y ∉ closedBall c R → b y = 0) :
    IntegrableOn (RieszGradientL2.applyFunction hb2 : Plane → Plane →L[ℝ] Plane) (exterior c R) volume ∧
      (∫ x in exterior c R, ‖(RieszGradientL2.applyFunction hb2 : Plane → Plane →L[ℝ] Plane) x‖) ≤
        (10 * Real.pi) * ∫ y : Plane, ‖b y‖ := by
  have hF := integrable_differenceDensity hb1 hR hs
  have hrep := RieszGradientKernel.ae_eq_gradient_kernel_on_open hb2 isClosed_closedBall.isOpen_compl hs
  have he : (RieszGradientL2.applyFunction hb2 : Plane → Plane →L[ℝ] Plane) =ᵐ[
      volume.restrict (exterior c R)] (fun x : Plane => ∫ y : Plane, differenceDensity b c (x, y)) := by
    filter_upwards [hrep.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (measurableSet_exterior c R)] with x hx hxE
    have hxO : x ∈ (closedBall c R)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      exact lt_of_lt_of_le (by linarith : R < 2 * R) hxE.le
    have hi := RieszGradientKernel.integrable_gradient_kernel_on_open hb2 isClosed_closedBall.isOpen_compl hs hxO
    exact (hx hxO).trans (kernel_cancellation hb1 hz c x hi).2
  have hL1 : IntegrableOn (RieszGradientL2.applyFunction hb2 : Plane → Plane →L[ℝ] Plane)
      (exterior c R) volume := hF.1.integral_prod_left.congr he.symm
  refine ⟨hL1, ?_⟩
  calc
    _ = ∫ x in exterior c R, ‖∫ y : Plane, differenceDensity b c (x, y)‖ :=
      integral_congr_ae (he.fun_comp norm)
    _ ≤ ∫ x in exterior c R, ∫ y : Plane, ‖differenceDensity b c (x, y)‖ :=
      integral_mono_ae hF.1.integral_prod_left.norm hF.1.norm.integral_prod_left
        (Eventually.of_forall fun x => norm_integral_le_integral_norm _)
    _ = ∫ p : Plane × Plane, ‖differenceDensity b c p‖
        ∂(volume.restrict (exterior c R)).prod volume := integral_integral hF.1.norm
    _ ≤ _ := hF.2

open CalderonZygmundStopping CalderonZygmundDecomposition BoxIntegral

def side (J : Cube) : ℝ := J.upper 0 - J.lower 0
def center (J : Cube) : Plane := ((J.lower 0 + J.upper 0) / 2 : ℝ) +
  ((J.lower 1 + J.upper 1) / 2 : ℝ) * Complex.I
def expandedCube (J : Cube) : Set Plane := closedBall (center J) (2 * side J)
def expandedCover {I : Cube} (π : Prepartition I) : Set Plane := ⋃ J ∈ π.boxes, expandedCube J

theorem side_pos (J : Cube) : 0 < side J := sub_pos.mpr (J.lower_lt_upper 0)

theorem planeCube_subset_closedBall {J : Cube} (hJ : IsCube J) :
    planeCube J ⊆ closedBall (center J) (side J) := by
  intro x hx
  have hxJ : Complex.measurableEquivPi x ∈ J := hx
  have hx0 := hxJ 0
  have hx1 := hxJ 1
  simp only [Complex.measurableEquivPi_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hx0 hx1
  have hr : |(x - center J).re| ≤ side J / 2 := by
    simp only [Complex.sub_re, center, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
      sub_self, add_zero]
    apply abs_le.mpr
    dsimp only [side]
    constructor <;> linarith [hx0.1, hx0.2]
  have hi : |(x - center J).im| ≤ side J / 2 := by
    simp only [Complex.sub_im, center, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one,
      mul_zero, zero_add, add_zero]
    apply abs_le.mpr
    dsimp only [side, IsCube] at hJ ⊢
    constructor <;> linarith [hx1.1, hx1.2]
  rw [mem_closedBall, dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem volumeReal_eq_side_sq {J : Cube} (hJ : IsCube J) : volumeReal J = side J ^ 2 := by
  rw [volumeReal, measureReal_def, Box.volume_apply', Fin.prod_univ_two]
  change (J.upper 0 - J.lower 0) * (J.upper 1 - J.lower 1) = _
  rw [← hJ]
  simp only [side, pow_two]

theorem measure_expandedCover_lt_top {I : Cube} (π : Prepartition I) :
    volume (expandedCover π) < ⊤ := by
  apply lt_of_le_of_lt (measure_biUnion_finset_le π.boxes expandedCube)
  exact ENNReal.sum_lt_top.mpr (fun J _ => measure_closedBall_lt_top)

theorem measureReal_expandedCover_le {I : Cube} (π : Prepartition I)
    (hCube : ∀ J ∈ π, IsCube J) :
    volume.real (expandedCover π) ≤ (4 * Real.pi) * ∑ J ∈ π.boxes, volumeReal J := by
  have hvol (J : Cube) (hJ : J ∈ π.boxes) :
      volume.real (expandedCube J) = (4 * Real.pi) * volumeReal J := by
    have hs := side_pos J
    rw [expandedCube, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * side J)]
    simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
    rw [volumeReal_eq_side_sq (hCube J hJ)]
    ring
  have hvolfinite (J : Cube) : volume (expandedCube J) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hfinite : (∑ J ∈ π.boxes, volume (expandedCube J)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun J _ => hvolfinite J)
  have hbound := ENNReal.toReal_mono hfinite
    (measure_biUnion_finset_le π.boxes expandedCube : volume (expandedCover π) ≤ _)
  rw [ENNReal.toReal_sum (fun J _ => hvolfinite J)] at hbound
  calc
    _ ≤ ∑ J ∈ π.boxes, volume.real (expandedCube J) := hbound
    _ = ∑ J ∈ π.boxes, (4 * Real.pi) * volumeReal J := Finset.sum_congr rfl hvol
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem bad_piece_exterior {f : Plane → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    {J : Cube} (hJ : IsCube J) :
    IntegrableOn (RieszGradientL2.applyFunction (memLp_bad hf2 J) : Plane → Plane →L[ℝ] Plane)
        (expandedCube J)ᶜ volume ∧
      (∫ x in (expandedCube J)ᶜ, ‖(RieszGradientL2.applyFunction (memLp_bad hf2 J) :
        Plane → Plane →L[ℝ] Plane) x‖) ≤ (10 * Real.pi) * ∫ y : Plane, ‖bad f J y‖ := by
  have he : (expandedCube J)ᶜ = exterior (center J) (side J) := by
    ext x
    simp only [expandedCube, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, exterior, mem_ofPred_eq]
  rw [he]
  apply integrable_and_integral_bad_exterior (integrable_bad hf1 J) (memLp_bad hf2 J)
    (integral_bad_eq_zero hf1 J) (side_pos J)
  filter_upwards [] with y hy
  exact bad_zero_off f J (fun hyJ => hy (planeCube_subset_closedBall hJ hyJ))

theorem finite_bad_exterior {f : Plane → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    {I : Cube} (π : Prepartition I) (hCube : ∀ J ∈ π, IsCube J) :
    IntegrableOn (fun x : Plane => ∑ J ∈ π.boxes,
      (RieszGradientL2.applyFunction (memLp_bad hf2 J) : Plane → Plane →L[ℝ] Plane) x)
        (expandedCover π)ᶜ volume ∧
      (∫ x in (expandedCover π)ᶜ, ‖∑ J ∈ π.boxes,
        (RieszGradientL2.applyFunction (memLp_bad hf2 J) : Plane → Plane →L[ℝ] Plane) x‖) ≤
          (20 * Real.pi) * ∫ y : Plane, ‖f y‖ := by
  have hsub (J : Cube) (hJ : J ∈ π.boxes) : (expandedCover π)ᶜ ⊆ (expandedCube J)ᶜ := by
    intro x hx hxJ
    exact hx (mem_iUnion₂.mpr ⟨J, hJ, hxJ⟩)
  have hL1 (J : Cube) (hJ : J ∈ π.boxes) :=
    (bad_piece_exterior hf1 hf2 (hCube J hJ)).1.mono_set (hsub J hJ)
  have hsum := integrable_finsetSum (μ := volume.restrict (expandedCover π)ᶜ) π.boxes
    (f := fun J x => (RieszGradientL2.applyFunction (memLp_bad hf2 J) : Plane → Plane →L[ℝ] Plane) x) hL1
  have hnorm := integrable_finsetSum (μ := volume.restrict (expandedCover π)ᶜ) π.boxes
    (fun J hJ => (hL1 J hJ).norm)
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∫ x in (expandedCover π)ᶜ, ∑ J ∈ π.boxes,
        ‖(RieszGradientL2.applyFunction (memLp_bad hf2 J) : Plane → Plane →L[ℝ] Plane) x‖ :=
      integral_mono_ae hsum.norm hnorm (Eventually.of_forall fun x => norm_sum_le _ _)
    _ = ∑ J ∈ π.boxes, ∫ x in (expandedCover π)ᶜ,
        ‖(RieszGradientL2.applyFunction (memLp_bad hf2 J) : Plane → Plane →L[ℝ] Plane) x‖ :=
      integral_finsetSum π.boxes (fun J hJ => (hL1 J hJ).norm)
    _ ≤ ∑ J ∈ π.boxes, (10 * Real.pi) * ∫ y : Plane, ‖bad f J y‖ := by
      apply Finset.sum_le_sum
      intro J hJ
      exact (setIntegral_mono_set (bad_piece_exterior hf1 hf2 (hCube J hJ)).1.norm
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall (hsub J hJ))).trans
          (bad_piece_exterior hf1 hf2 (hCube J hJ)).2
    _ = (10 * Real.pi) * ∑ J ∈ π.boxes, ∫ y : Plane, ‖bad f J y‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (10 * Real.pi) * (2 * ∫ y : Plane, ‖f y‖) :=
      mul_le_mul_of_nonneg_left (sum_integral_norm_bad_le hf1 π) (by positivity)
    _ = _ := by ring

theorem memLp_totalBad {f : Plane → ℝ} (hf : MemLp f 2 volume) {I : Cube} (π : Prepartition I) :
    MemLp (totalBad f π) 2 volume := memLp_finsetSum π.boxes (fun J _ => memLp_bad hf J)

theorem operator_totalBad_ae {f : Plane → ℝ} (hf : MemLp f 2 volume) {I : Cube} (π : Prepartition I) :
    (RieszGradientL2.applyFunction (memLp_totalBad hf π) : Plane → Plane →L[ℝ] Plane) =ᵐ[volume]
      (fun x : Plane => ∑ J ∈ π.boxes,
        (RieszGradientL2.applyFunction (memLp_bad hf J) : Plane → Plane →L[ℝ] Plane) x) := by
  let bclass : Cube → RieszGradientL2.RealL2 := fun J => (memLp_bad hf J).toLp (bad f J)
  have hb : (memLp_totalBad hf π).toLp (totalBad f π) = ∑ J ∈ π.boxes, bclass J := by
    apply Lp.ext
    filter_upwards [(memLp_totalBad hf π).coeFn_toLp,
      Lp.coeFn_fun_finsetSum π.boxes bclass,
      (ae_ball_iff π.boxes.countable_toSet).mpr (fun J _ => (memLp_bad hf J).coeFn_toLp)] with x hx hs hb
    rw [hx, hs]
    exact Finset.sum_congr rfl (fun J hJ => (hb J hJ).symm)
  change (RieszGradientL2.operator ((memLp_totalBad hf π).toLp (totalBad f π)) :
    Plane → Plane →L[ℝ] Plane) =ᵐ[volume] _
  rw [hb, _root_.map_sum]
  exact Lp.coeFn_fun_finsetSum π.boxes (fun J => RieszGradientL2.operator (bclass J))

theorem totalBad_exterior {f : Plane → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    {I : Cube} (π : Prepartition I) (hCube : ∀ J ∈ π, IsCube J) :
    IntegrableOn (RieszGradientL2.applyFunction (memLp_totalBad hf2 π) :
      Plane → Plane →L[ℝ] Plane) (expandedCover π)ᶜ volume ∧
      (∫ x in (expandedCover π)ᶜ, ‖(RieszGradientL2.applyFunction (memLp_totalBad hf2 π) :
        Plane → Plane →L[ℝ] Plane) x‖) ≤ (20 * Real.pi) * ∫ y : Plane, ‖f y‖ := by
  have he := (operator_totalBad_ae hf2 π).filter_mono
    (ae_mono (Measure.restrict_le_self (s := (expandedCover π)ᶜ)))
  have h := finite_bad_exterior hf1 hf2 π hCube
  exact ⟨h.1.congr he.symm, (integral_congr_ae (he.fun_comp norm)).trans_le h.2⟩

end EulerLean.Euler.CalderonZygmundBadExterior
