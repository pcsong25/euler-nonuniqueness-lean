import EulerLean.Vortex.OffsetErrors
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Genuine perturbed source shape jets on the original box

Source PDF pp.33--34,(4.7). One constant before ALL phases/data bounds the
actual fixed-chart jet of a perturbed four-centroid configuration. The
existing full point field contributes the true quadratic offset error;
the actual remote derivative is used on ONE convex region containing ALL
centroids, and actual residual component errors are retained.

The given source-chart identity reconstructs the configuration about its
ARBITRARY actual mean and derives pair diameter4. A common remote velocity
and arbitrary common frame velocity cancel under the REAL axes CLM. Its
operator norm and the proved uniform source-chart Jacobian bound control
the remaining perturbation before the true chain rule. The SAME fixed
chart anchor theta0 is used throughout the jet; no phase retuning occurs.

This finite calculus implication takes a TRUE configuration jet and honest
spatial/residual data. The original-flow hierarchy consumer must derive
those inputs; no actual Euler evolution, endpoint jet, concentration,
stopped history or integrated numerical allowance is claimed here.
-/

noncomputable section
namespace EulerLean.Vortex.PerturbedSourceShapeRate
open Set FullChartSmooth ConfigurationField

private theorem axes_constant (c : Plane) : CenteredChart.axesCLM (fun _ : Fin 4 => c)=0 := by
  change (((c-c)/(2:Plane),(c-c)/(2:Plane)),(c+c-c-c)/(2:Plane))=0
  simp

/-- True perturbed configuration dynamics give source shape dynamics and a derived error. -/
theorem exists_bound : ∃ C : ℝ, 0 < C ∧ ∀ θ₀ : ℝ, ∀ p : Parameters,
    ∀ (y : ℝ → Configuration) (t a M E : ℝ) (V : Plane → Plane)
      (δ : Configuration) (c : Plane) (S : Set Plane),
    p.1 ∈ smallSaddleBox → |p.2.1-θ₀| ≤ Real.pi/8 → ‖p.2.2‖ ≤ 1/16 →
    CenteredChart.axesCLM (y t)=inverseTuple p →
    Convex ℝ S → (∀ i, y t i ∈ S) →
    (∀ x ∈ S, DifferentiableAt ℝ V x) → (∀ x ∈ S, ‖fderiv ℝ V x‖ ≤ M) →
    (∀ i, ‖δ i‖ ≤ E) →
    HasDerivAt y (a • field (y t)+(fun i => V (y t i)+δ i-c)) t →
    ∃ v : Parameters,
      HasDerivAt (fun s => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y s))) v t ∧
      ‖v-a • OffsetErrors.centralShapeVelocity (inverseTuple p)‖ ≤ C*(|a| *‖p.2.2‖^2+M+E) := by
  obtain ⟨Cp,hCp,hPoint⟩ := OffsetErrors.source_box_shape_velocity_error_at_state
  obtain ⟨Cf,hCf,hForward⟩ := ForwardChart.source_box_forward_derivative_bound
  let K := Cf*‖CenteredChart.axesCLM‖
  let C := Cp+4*K+1
  have hK : 0 ≤ K := mul_nonneg hCf.le (norm_nonneg _)
  refine ⟨C,by dsimp only [C];linarith,?_⟩
  intro θ₀ p y t a M E V δ c S hp hθ hξ haxes hS hinside hVD hDG hδ hJet
  let D := fderiv ℝ (ForwardChart.forward θ₀) (CenteredChart.axesCLM (y t))
  let epoint : Configuration := fun i => V (y t i)+δ i-c
  let e : Configuration := fun i => V (y t i)-V (y t 0)+δ i
  have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ V (y t 0))).trans (hDG _ (hinside 0))
  have hE : 0 ≤ E := (norm_nonneg (δ 0)).trans (hδ 0)
  have hA : |p.1.1-1| ≤ 1/16 := by apply abs_le.mpr;constructor <;> linarith [hp.1.1,hp.1.2]
  have hU : |p.1.2.1| ≤ 1/16 := by apply abs_le.mpr;constructor <;> linarith [hp.2.1.1,hp.2.1.2]
  have hV : |p.1.2.2| ≤ 1/16 := by apply abs_le.mpr;constructor <;> linarith [hp.2.2.1,hp.2.2.2]
  have hGeometry := CenteredGeometry.source_box_geometry p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 hA hU hV hξ
  have hrec : (fun i => centroid (y t 0) (y t 1) (y t 2) (y t 3)+inverseConfiguration p i)=y t := by
    have hh := OffsetErrors.configuration_reconstruction (y t)
    rw [haxes] at hh
    exact hh
  have hDist (i : Fin 4) : ‖y t i-y t 0‖ ≤ 4 := by
    have hid : y t i-y t 0=inverseConfiguration p i-inverseConfiguration p 0 := by
      rw [←hrec]
      simp only [add_sub_add_left_eq_sub]
    rw [hid]
    have hg (j : Fin 4) : ‖inverseConfiguration p j‖ ≤ 2 := hGeometry.2.1 j
    exact (norm_sub_le _ _).trans (by linarith [hg i,hg 0])
  have heBound : ‖e‖ ≤ 4*M+E := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hRemote := hS.norm_image_sub_le_of_norm_fderiv_le hVD hDG (hinside 0) (hinside i)
    have hR := hRemote.trans (mul_le_mul_of_nonneg_left (hDist i) hM)
    dsimp only [e]
    exact (norm_add_le _ _).trans (by linarith [hR,hδ i])
  have heq : epoint=e+(fun _ : Fin 4 => V (y t 0)-c) := by
    funext i
    dsimp only [epoint,e,Pi.add_apply]
    abel
  have hDomain : CenteredChart.axesCLM (y t) ∈ ForwardChart.domain θ₀ := by
    rw [haxes]
    exact LocalChart.physical_subset_forwardDomain θ₀
      (LocalChart.inverseTuple_mem_physicalDomain θ₀ p
        (LocalChart.source_box_mem_parameterDomain θ₀ p hp hθ))
  have hD : ‖D‖ ≤ Cf := by
    have hh := hForward θ₀ p hp hθ hξ
    rw [←haxes] at hh
    calc
      ‖D‖ ≤ ‖D‖+‖fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (CenteredChart.axesCLM (y t))‖ :=
        le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (CenteredChart.axesCLM (y t))))
      _ ≤ Cf := hh
  have hJetAxes := CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt t hJet
  have hJetChart := ((ForwardChart.contDiffAt_forward θ₀ _ hDomain).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hJetAxes
  let v := D (CenteredChart.axesCLM (a • field (y t)+epoint))
  have hv : v=a • D (CenteredChart.axesCLM (field (y t)))+D (CenteredChart.axesCLM e) := by
    simp only [v,heq,map_add,map_smul,axes_constant,add_zero]
  have hPoint' : ‖D (CenteredChart.axesCLM (field (y t)))-OffsetErrors.centralShapeVelocity (inverseTuple p)‖ ≤ Cp*‖p.2.2‖^2 :=
    hPoint θ₀ p (y t) hp hθ hξ haxes
  have hError : ‖D (CenteredChart.axesCLM e)‖ ≤ K*(4*M+E) := by
    calc
      _ ≤ ‖D‖*‖CenteredChart.axesCLM e‖ := D.le_opNorm _
      _ ≤ Cf*(‖CenteredChart.axesCLM‖*‖e‖) := mul_le_mul hD (CenteredChart.axesCLM.le_opNorm e) (norm_nonneg _) hCf.le
      _ = K*‖e‖ := by dsimp only [K];ring
      _ ≤ K*(4*M+E) := mul_le_mul_of_nonneg_left heBound hK
  refine ⟨v,hJetChart,?_⟩
  have hvDiff : v-a • OffsetErrors.centralShapeVelocity (inverseTuple p)=
      a • (D (CenteredChart.axesCLM (field (y t)))-OffsetErrors.centralShapeVelocity (inverseTuple p))+D (CenteredChart.axesCLM e) := by
    rw [hv,smul_sub]
    abel
  rw [hvDiff]
  calc
    _ ≤ ‖a • (D (CenteredChart.axesCLM (field (y t)))-OffsetErrors.centralShapeVelocity (inverseTuple p))‖+‖D (CenteredChart.axesCLM e)‖ := norm_add_le _ _
    _ ≤ |a| *(Cp*‖p.2.2‖^2)+K*(4*M+E) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left hPoint' (abs_nonneg a)) hError
    _ ≤ _ := by
      dsimp only [C]
      nlinarith [mul_nonneg hCp.le (sq_nonneg ‖p.2.2‖),
        mul_nonneg hK (mul_nonneg (abs_nonneg a) (sq_nonneg ‖p.2.2‖)),
        mul_nonneg hCp.le hM,mul_nonneg hCp.le hE,mul_nonneg hK hE,
        mul_nonneg (abs_nonneg a) (sq_nonneg ‖p.2.2‖)]

end EulerLean.Vortex.PerturbedSourceShapeRate
