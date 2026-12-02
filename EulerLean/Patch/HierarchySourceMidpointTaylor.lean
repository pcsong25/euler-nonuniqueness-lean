import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Patch.PhysicalHierarchySourceSpatialBounds
import EulerLean.Patch.HierarchyExteriorSpatialRegularity

/-!
# Actual physical remote Taylor bound for the signed midpoint offset

Source PDF p.33, proof of (4.6). Honest CURRENT unit-mass/nonnegative
finite-hierarchy data and the stopped configuration carriers give genuine
spatial smoothness, gradient control and the ALL-index coarse Hessian
bound for the literal OTHER-index/all-four Gamma-weighted remote field.
No norm/jet/Taylor certificate is supplied. All observations and moments
in this module use ORIGINAL physical coordinates, not normalized eta.

On ONE entire convex configuration ball the actual arithmetic mean lies
in the same ball. The neutral four-patch expansion and exact second-
moment shift then give the source half-signed-average estimate with
M1=64*h^beta and M2=256*h^beta*R_n^(nu-3), including n=0. A supplied
honest physical center-radius D further bounds the center moment by
4*D^2; D may later be d_n*ellPlus. No desired confinement is assumed.

This is a selected-time STATIC producer. The genuine midpoint transport
law and current-data derivation from initial transport are separate
consumers, as are offset confinement and integrated action/rotation/W
budgets. No centroid/impulse ODE, future support, phase choice, material
time jet or joint spacetime infinity is inferred.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceMidpointTaylor
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open scoped ENNReal Topology

/-- Honest current localization/probability data derive the actual physical
remote Taylor and half-signed-average bounds, including the outermost index. -/
theorem bound {q L δ : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    {n N : ℕ} (hnN : n ≤ N) (μ : ℕ → Fin 4 → Plane → ℝ) (Z : Plane)
    (h1 : ∀ k ≤ N, ∀ i, Integrable (μ k i) volume)
    (hTop : ∀ i, MemLp (μ n i) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ k i x)
    (hmass : ∀ k ≤ N, ∀ i, (∫ x : Plane, μ k i x)=1)
    (hcarrier : ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k i x=0)
    (hCenters : ∀ i, center (μ n i) ∈
      Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) :
    let V := HierarchyExteriorFiniteGradient.field q L N n strength μ
    let c := Vortex.centroid (center (μ n 0)) (center (μ n 1)) (center (μ n 2)) (center (μ n 3))
    let χ := midpointOffset (center (μ n 0)) (center (μ n 1)) (center (μ n 2)) (center (μ n 3))
    let M1 := 64*Scales.h L^Scales.beta q
    let M2 := 256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
    let J := (∑ i, ‖center (μ n i)-c‖^2) + ∑ i, variance (μ n i)
    (∀ i, Integrable (fun x : Plane => μ n i x • V x) volume ∧
      Integrable (fun x : Plane => μ n i x*‖x-c‖^2) volume) ∧
      ‖(∑ i, strength i • ∫ x : Plane, μ n i x • V x)-(2 : ℝ) • fderiv ℝ V c χ‖ ≤ M2*J ∧
      ‖(1/2 : ℝ) • ∑ i, strength i • ∫ x : Plane, μ n i x • V x‖ ≤
        M1*‖χ‖+(M2/2)*J ∧
      ∀ D : ℝ, (∀ i, ‖center (μ n i)-c‖ ≤ D) →
        ‖(1/2 : ℝ) • ∑ i, strength i • ∫ x : Plane, μ n i x • V x‖ ≤
          M1*‖χ‖+2*M2*D^2+(M2/2)*(∑ i, variance (μ n i)) := by
  dsimp only
  let V := HierarchyExteriorFiniteGradient.field q L N n strength μ
  let z := Z+(Scales.R L n : Plane)
  let r := δ*Scales.R L n
  let c := Vortex.centroid (center (μ n 0)) (center (μ n 1)) (center (μ n 2)) (center (μ n 3))
  let χ := midpointOffset (center (μ n 0)) (center (μ n 1)) (center (μ n 2)) (center (μ n 3))
  let M1 := 64*Scales.h L^Scales.beta q
  let M2 := 256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
  let J := (∑ i, ‖center (μ n i)-c‖^2) + ∑ i, variance (μ n i)
  have hr : 0 < r := mul_pos hδ (Scales.R_pos L n)
  have hU (x : Plane) (hx : x ∈ Metric.closedBall z r) :
      x ∈ Metric.ball z (2*δ*Scales.R L n) := by
    have hh := Metric.mem_closedBall.mp hx
    change dist x z < 2*δ*Scales.R L n
    dsimp only [r] at hr hh
    linarith
  have hSmooth := (HierarchyExteriorSpatialRegularity.spatially_smooth (q := q) (n := n)
    hL hδ.le hδmax strength μ Z h1 hcarrier).1
  have hV (x : Plane) (hx : x ∈ Metric.closedBall z r) : ContDiffAt ℝ 2 V x := by
    exact ((hSmooth x (hU x hx)).contDiffAt (Metric.isOpen_ball.mem_nhds (hU x hx))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hε (i : Fin 4) : |strength i|=1 := by fin_cases i <;> norm_num [strength]
  have hH (x : Plane) (hx : x ∈ Metric.closedBall z r) : ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ M2 :=
    PhysicalHierarchySourceSpatialBounds.hessian_bound_all_indices hq hL hδ.le hδmax hnN strength hε μ Z x
      h1 hpos hmass hcarrier (hU x hx)
  have ht := NeutralClusterVelocityTaylor.about_mean_bound hV hH hTop
    (hpos n hnN) (hmass n hnN) (hcarrier n hnN) hCenters
  have hc : c ∈ Metric.closedBall z r :=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i => center (μ n i)) hCenters
  have hD : ‖fderiv ℝ V c‖ ≤ M1 :=
    (HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ.le hδmax hnN strength hε μ Z c
      h1 hpos hmass hcarrier (Metric.ball_subset_closedBall (hU c hc))).2.2
  let F := ∑ i, strength i • ∫ x : Plane, μ n i x • V x
  have heq : (1/2 : ℝ) • F = fderiv ℝ V c χ + (1/2 : ℝ) • (F-(2 : ℝ) • fderiv ℝ V c χ) := by
    module
  have hHalf : ‖(1/2 : ℝ) • F‖ ≤ M1*‖χ‖+(M2/2)*J := by
    rw [heq]
    calc
      _ ≤ ‖fderiv ℝ V c χ‖ + ‖(1/2 : ℝ) • (F-(2 : ℝ) • fderiv ℝ V c χ)‖ := norm_add_le _ _
      _ ≤ M1*‖χ‖+(1/2)*(M2*J) := by
        apply add_le_add
        · exact ((fderiv ℝ V c).le_opNorm χ).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg χ))
        · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
          exact mul_le_mul_of_nonneg_left ht.2 (by norm_num)
      _ = _ := by ring
  refine ⟨ht.1, ht.2, hHalf, ?_⟩
  intro D hRadius
  have hSum : (∑ i, ‖center (μ n i)-c‖^2) ≤ 4*D^2 := by
    calc
      _ ≤ ∑ _i : Fin 4, D^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hRadius i) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hM2 : 0 ≤ M2 := mul_nonneg (by norm_num)
    (mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le)
  have hMhalf : 0 ≤ M2/2 := div_nonneg hM2 (by norm_num)
  have hJ : J ≤ 4*D^2+∑ i, variance (μ n i) := by
    dsimp only [J]
    linarith only [hSum]
  calc
    _ ≤ M1*‖χ‖+(M2/2)*J := hHalf
    _ ≤ M1*‖χ‖+(M2/2)*(4*D^2+∑ i, variance (μ n i)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ hMhalf)
    _ = _ := by ring

end EulerLean.Patch.HierarchySourceMidpointTaylor
