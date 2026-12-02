import EulerLean.Euler.CalderonZygmundStopping
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual finite good/bad decomposition on the physical Euclidean plane

The stopping squares are CONSTRUCTED by CalderonZygmundStopping from only
an actual continuous compact scalar f and height a>0. This module defines
the signed average on each square, the actual indicator bad function
b_Q=1_Q*(f-average_Q f), and g=f-sum_Q b_Q. No good/bad property, stopping
cube, cancellation or integrability assertion is supplied as an input to
the final existence theorem.

The physical square volumes are positive and finite BEFORE forming their
averages and integrating their constant terms. Every b_Q is genuinely L1,
has integral zero and vanishes off its square. Actual disjointness and
absolute tested integrability precede the finite integral sums. They give
sum_Q ||b_Q||_1 <=2||f||_1, while g is L1 with norm <=3||f||_1 and satisfies
|g|<=4a at EVERY point. The identity f=g+sum_Q b_Q is pointwise, including
all half-open square boundaries. The squares form a genuine finite (hence
countable) disjoint family of actual Euclidean squares with total volume
at most ||f||_1/a.

Actual bounded-L1 domination proves g is L2 and integral |g|^2 <=12a||f||_1.
Each bad function also belongs to every Lp to which f belongs, so the final
continuous compact data give genuine L2 membership of every b_Q. These are
function-space facts BEFORE any singular operator is applied. An actual
L2 operator on nonsmooth functions, its off-source kernel representation,
weak type (1,1) and general-q interpolation remain separate prerequisites.
-/

noncomputable section
namespace EulerLean.Euler.CalderonZygmundDecomposition
open Set Filter MeasureTheory BoxIntegral CalderonZygmundStopping
open scoped ENNReal Topology

def average (f : Plane → ℝ) (J : Cube) : ℝ :=
  (volumeReal J)⁻¹ * ∫ x : Plane in planeCube J, f x

def bad (f : Plane → ℝ) (J : Cube) : Plane → ℝ :=
  (planeCube J).indicator (fun x => f x - average f J)

def totalBad {I : Cube} (f : Plane → ℝ) (π : Prepartition I) (x : Plane) : ℝ :=
  ∑ J ∈ π.boxes, bad f J x

def good {I : Cube} (f : Plane → ℝ) (π : Prepartition I) (x : Plane) : ℝ :=
  f x - totalBad f π x

theorem measurableSet_planeCube (J : Cube) : MeasurableSet (planeCube J) :=
  J.measurableSet_coe.preimage Complex.measurableEquivPi.measurable

theorem measure_planeCube_lt_top (J : Cube) : (volume : Measure Plane) (planeCube J) < ⊤ := by
  have h : 0 < ((volume : Measure Plane) (planeCube J)).toReal := by
    change 0 < (volume : Measure Plane).real (planeCube J)
    rw [planeCube_volume]
    exact volumeReal_pos J
  exact (ENNReal.toReal_pos_iff.mp h).2

theorem bad_zero_off (f : Plane → ℝ) (J : Cube) {x : Plane} (hx : x ∉ planeCube J) : bad f J x = 0 :=
  indicator_of_notMem hx _

theorem integrable_bad {f : Plane → ℝ} (hf : Integrable f volume) (J : Cube) :
    Integrable (bad f J) volume :=
  (hf.integrableOn.sub (integrableOn_const (measure_planeCube_lt_top J).ne)).integrable_indicator
    (measurableSet_planeCube J)

theorem memLp_bad {p : ℝ≥0∞} {f : Plane → ℝ} (hf : MemLp f p volume) (J : Cube) :
    MemLp (bad f J) p volume := by
  have hconst := memLp_indicator_const p (measurableSet_planeCube J) (average f J)
    (Or.inr (measure_planeCube_lt_top J).ne)
  have he : bad f J = (planeCube J).indicator f - (planeCube J).indicator (fun _ => average f J) := by
    funext x
    by_cases hx : x ∈ planeCube J <;> simp [bad, hx]
  rw [he]
  exact (hf.indicator (measurableSet_planeCube J)).sub hconst

theorem integral_bad_eq_zero {f : Plane → ℝ} (hf : Integrable f volume) (J : Cube) :
    (∫ x : Plane, bad f J x) = 0 := by
  rw [bad, integral_indicator (measurableSet_planeCube J),
    integral_sub hf.integrableOn (integrableOn_const (measure_planeCube_lt_top J).ne),
    setIntegral_const, smul_eq_mul, planeCube_volume, average]
  field_simp [(volumeReal_pos J).ne']
  ring

theorem norm_average_mul_volume_le {f : Plane → ℝ} (_hf : Integrable f volume) (J : Cube) :
    ‖average f J‖ * volumeReal J ≤ ∫ x : Plane in planeCube J, ‖f x‖ := by
  have hp := volumeReal_pos J
  have hn := norm_integral_le_integral_norm (μ := volume.restrict (planeCube J)) f
  have he : ‖average f J‖ * volumeReal J = ‖∫ x : Plane in planeCube J, f x‖ := by
    rw [average, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
    field_simp [hp.ne']
  rw [he]
  exact hn

theorem norm_average_le {f : Plane → ℝ} (hf : Integrable f volume) (J : Cube) {A : ℝ}
    (hA : (∫ x : Plane in planeCube J, ‖f x‖) ≤ A * volumeReal J) : ‖average f J‖ ≤ A := by
  exact le_of_mul_le_mul_right ((norm_average_mul_volume_le hf J).trans hA) (volumeReal_pos J)

theorem integral_norm_bad_le {f : Plane → ℝ} (hf : Integrable f volume) (J : Cube) :
    (∫ x : Plane, ‖bad f J x‖) ≤ 2 * ∫ x : Plane in planeCube J, ‖f x‖ := by
  have hc : IntegrableOn (fun _ : Plane => average f J) (planeCube J) volume :=
    integrableOn_const (measure_planeCube_lt_top J).ne
  have hcn : IntegrableOn (fun _ : Plane => ‖average f J‖) (planeCube J) volume :=
    integrableOn_const (measure_planeCube_lt_top J).ne
  have he : (fun x : Plane => ‖bad f J x‖) =
      (planeCube J).indicator (fun x => ‖f x - average f J‖) := by
    funext x
    by_cases hx : x ∈ planeCube J <;> simp [bad, hx]
  calc
    _ = ∫ x : Plane in planeCube J, ‖f x - average f J‖ := by
      rw [he, integral_indicator (measurableSet_planeCube J)]
    _ ≤ ∫ x : Plane in planeCube J, (‖f x‖ + ‖average f J‖) :=
      setIntegral_mono_on (hf.integrableOn.sub hc).norm (hf.norm.integrableOn.add hcn)
        (measurableSet_planeCube J) (fun x _ => norm_sub_le _ _)
    _ = (∫ x : Plane in planeCube J, ‖f x‖) + ‖average f J‖ * volumeReal J := by
      rw [integral_add hf.norm.integrableOn hcn, setIntegral_const, smul_eq_mul, planeCube_volume]
      ring
    _ ≤ _ := by linarith [norm_average_mul_volume_le hf J]

theorem sum_plane_mass_le {f : Plane → ℝ} (hf : Integrable f volume) {I : Cube}
    (π : Prepartition I) : (∑ J ∈ π.boxes, ∫ x : Plane in planeCube J, ‖f x‖) ≤ ∫ x : Plane, ‖f x‖ := by
  calc
    _ = ∫ x : Plane in ⋃ J ∈ π.boxes, planeCube J, ‖f x‖ :=
      (integral_biUnion_finset π.boxes (fun J _ => measurableSet_planeCube J)
        (planeCubes_pairwiseDisjoint π) (fun J _ => hf.norm.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _)

theorem sum_integral_norm_bad_le {f : Plane → ℝ} (hf : Integrable f volume) {I : Cube}
    (π : Prepartition I) : (∑ J ∈ π.boxes, ∫ x : Plane, ‖bad f J x‖) ≤ 2 * ∫ x : Plane, ‖f x‖ := by
  calc
    _ ≤ ∑ J ∈ π.boxes, 2 * ∫ x : Plane in planeCube J, ‖f x‖ :=
      Finset.sum_le_sum fun J _ => integral_norm_bad_le hf J
    _ = 2 * (∑ J ∈ π.boxes, ∫ x : Plane in planeCube J, ‖f x‖) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_plane_mass_le hf π) (by norm_num)

theorem good_eq_average_of_mem {I J : Cube} (f : Plane → ℝ) (π : Prepartition I)
    (hJ : J ∈ π) {x : Plane} (hx : x ∈ planeCube J) : good f π x = average f J := by
  classical
  have he : totalBad f π x = bad f J x := by
    apply Finset.sum_eq_single J
    · intro K hK hKJ
      apply bad_zero_off
      intro hxK
      exact Set.disjoint_left.mp ((planeCubes_pairwiseDisjoint π) hK hJ hKJ) hxK hx
    · intro hn
      exact False.elim (hn hJ)
  change f x - totalBad f π x = average f J
  rw [he]
  simp only [bad, indicator_of_mem hx]
  ring

theorem good_eq_of_notMem {I : Cube} (f : Plane → ℝ) (π : Prepartition I)
    {x : Plane} (hx : x ∉ Complex.measurableEquivPi ⁻¹' π.iUnion) : good f π x = f x := by
  have hz : totalBad f π x = 0 := by
    apply Finset.sum_eq_zero
    intro J hJ
    apply bad_zero_off
    intro hxJ
    exact hx ((π.mem_iUnion).mpr ⟨J, hJ, hxJ⟩)
  simp only [good, hz, sub_zero]

theorem integrable_good {f : Plane → ℝ} (hf : Integrable f volume) {I : Cube} (π : Prepartition I) :
    Integrable (good f π) volume := by
  have hb := integrable_finsetSum π.boxes (fun J _ => integrable_bad hf J)
  convert! hf.sub hb using 1

theorem integral_norm_good_le {f : Plane → ℝ} (hf : Integrable f volume) {I : Cube} (π : Prepartition I) :
    (∫ x : Plane, ‖good f π x‖) ≤ 3 * ∫ x : Plane, ‖f x‖ := by
  have hbn := integrable_finsetSum π.boxes (fun J _ => (integrable_bad hf J).norm)
  have hp (x : Plane) : ‖good f π x‖ ≤ ‖f x‖ + ∑ J ∈ π.boxes, ‖bad f J x‖ := by
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le π.boxes (fun J => bad f J x)))
  calc
    _ ≤ ∫ x : Plane, (‖f x‖ + ∑ J ∈ π.boxes, ‖bad f J x‖) :=
      integral_mono_ae (integrable_good hf π).norm (hf.norm.add hbn) (Eventually.of_forall hp)
    _ = (∫ x : Plane, ‖f x‖) + ∑ J ∈ π.boxes, ∫ x : Plane, ‖bad f J x‖ := by
      rw [integral_add hf.norm hbn, integral_finsetSum π.boxes (fun J _ => (integrable_bad hf J).norm)]
    _ ≤ _ := by linarith [sum_integral_norm_bad_le hf π]

theorem norm_good_le {f : Plane → ℝ} (hf : Integrable f volume) {I : Cube}
    (π : Prepartition I) {A : ℝ}
    (havg : ∀ J ∈ π, (∫ x : Plane in planeCube J, ‖f x‖) ≤ A * volumeReal J)
    (hout : ∀ x ∉ Complex.measurableEquivPi ⁻¹' π.iUnion, ‖f x‖ ≤ A) : ∀ x, ‖good f π x‖ ≤ A := by
  intro x
  by_cases hx : x ∈ Complex.measurableEquivPi ⁻¹' π.iUnion
  · obtain ⟨J, hJ, hxJ⟩ := (π.mem_iUnion).mp hx
    rw [good_eq_average_of_mem f π hJ hxJ]
    exact norm_average_le hf J (havg J hJ)
  · rw [good_eq_of_notMem f π hx]
    exact hout x hx

theorem decomposition_identity {I : Cube} (f : Plane → ℝ) (π : Prepartition I) (x : Plane) :
    f x = good f π x + ∑ J ∈ π.boxes, bad f J x := by
  simp only [good, totalBad]
  ring

theorem memLp_two_good_and_bound {f : Plane → ℝ} (hf : Integrable f volume) {I : Cube}
    (π : Prepartition I) {a : ℝ} (ha : 0 < a) (hgood : ∀ x, ‖good f π x‖ ≤ 4 * a) :
    MemLp (good f π) 2 volume ∧ Integrable (fun x : Plane => ‖good f π x‖ ^ 2) volume ∧
      (∫ x : Plane, ‖good f π x‖ ^ 2) ≤ 12 * a * ∫ x : Plane, ‖f x‖ := by
  have hg := integrable_good hf π
  have hmajor := hg.norm.const_mul (4 * a)
  have hpoint (x : Plane) : ‖good f π x‖ ^ 2 ≤ (4 * a) * ‖good f π x‖ := by
    nlinarith [hgood x, norm_nonneg (good f π x)]
  have hi : Integrable (fun x : Plane => ‖good f π x‖ ^ 2) volume := by
    apply hmajor.mono' (hg.aestronglyMeasurable.norm.pow 2)
    exact Eventually.of_forall fun x => by
      change ‖‖good f π x‖ ^ 2‖ ≤ (4 * a) * ‖good f π x‖
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hi, hi, ?_⟩
  calc
    _ ≤ ∫ x : Plane, (4 * a) * ‖good f π x‖ := integral_mono_ae hi hmajor (Eventually.of_forall hpoint)
    _ = (4 * a) * ∫ x : Plane, ‖good f π x‖ := integral_const_mul _ _
    _ ≤ (4 * a) * (3 * ∫ x : Plane, ‖f x‖) :=
      mul_le_mul_of_nonneg_left (integral_norm_good_le hf π) (by positivity)
    _ = _ := by ring

theorem exists_decomposition {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) :
    ∃ (I : Cube) (π : Prepartition I),
      Set.Pairwise (π.boxes : Set Cube) (fun J K => Disjoint (planeCube J) (planeCube K)) ∧
      (∀ J ∈ π, IsCube J) ∧
      (∑ J ∈ π.boxes, (volume : Measure Plane).real (planeCube J)) ≤ (∫ x : Plane, ‖f x‖) / a ∧
      Integrable (good f π) volume ∧ (∀ x, ‖good f π x‖ ≤ 4 * a) ∧
      (∫ x : Plane, ‖good f π x‖) ≤ 3 * ∫ x : Plane, ‖f x‖ ∧
      MemLp (good f π) 2 volume ∧ Integrable (fun x : Plane => ‖good f π x‖ ^ 2) volume ∧
      (∫ x : Plane, ‖good f π x‖ ^ 2) ≤ 12 * a * ∫ x : Plane, ‖f x‖ ∧
      (∀ J ∈ π, Integrable (bad f J) volume ∧ MemLp (bad f J) 2 volume ∧ (∫ x : Plane, bad f J x) = 0 ∧
        ∀ x ∉ planeCube J, bad f J x = 0) ∧
      (∑ J ∈ π.boxes, ∫ x : Plane, ‖bad f J x‖) ≤ 2 * ∫ x : Plane, ‖f x‖ ∧
      ∀ x, f x = good f π x + ∑ J ∈ π.boxes, bad f J x := by
  obtain ⟨I, π, hfi, hrows, hI, hlow, hupp, hcover, hvol, hout⟩ := exists_plane_stopping_cover hf hc ha
  have hgood : ∀ x, ‖good f π x‖ ≤ 4 * a := norm_good_le hfi π
    (fun J hJ => by simpa only [planeCube_volume] using hupp J hJ) hout
  have hL2 := memLp_two_good_and_bound hfi π ha hgood
  refine ⟨I, π, planeCubes_pairwiseDisjoint π, (fun J hJ => (hlow J hJ).1), hvol,
    integrable_good hfi π, hgood, integral_norm_good_le hfi π, hL2.1, hL2.2.1, hL2.2.2,
    ?_, sum_integral_norm_bad_le hfi π, decomposition_identity f π⟩
  intro J hJ
  exact ⟨integrable_bad hfi J, memLp_bad (hf.memLp_of_hasCompactSupport hc) J,
    integral_bad_eq_zero hfi J, fun _ hx => bad_zero_off f J hx⟩

end EulerLean.Euler.CalderonZygmundDecomposition
