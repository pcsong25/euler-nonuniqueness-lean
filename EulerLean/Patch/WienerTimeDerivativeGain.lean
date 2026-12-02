import EulerLean.Patch.WienerDerivativeGain
import EulerLean.Patch.WienerTimeCompactness
import Mathlib.Tactic

/-!
# Actual compact-time convergence with one gained Wiener derivative

Source PDF p.86: larger-radius order-k control yields compact smaller-radius
order-(k+1) control. The input paths here have ONLY genuine order-k Banach
first derivatives with a common bound and initial norm bound.

At the actual intermediate radius (rho+sigma)/2, the genuine mixed-order
linear operator supplies order-(k+1) paths. Its REAL derivative chain rule
proves their actual jets and norm bounds; no stronger path bound is assumed.
`WienerTimeCompactness` then gives uniform-time convergence after restriction
to rho. Injectivity of the positive-weight coefficient map proves this
composition equals the direct mixed-order operator, preserving the literal
physical Fourier coefficients.

The single subsequence works for ALL times and coefficient indices. Its
limit has genuine weighted summability, norm bounded by
`(1+2/(sigma-rho))*(M+L*T)`, and the corresponding time Lipschitz bound.
The statement includes T=0. For k=1 this is precisely compact-time order-one
to order-two gain on the analytic scale. No derivative of the TIME limit,
Galerkin equation, nonlinear right-side convergence or contour evolution
is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.WienerTimeDerivativeGain
open Set Filter Metric WeightedWienerSpace WienerRadiusRestriction WienerTimeCompactness
open scoped Topology NNReal BoundedContinuousFunction
local notation "E" => Space ℤ

def middle (ρ σ : ℝ) : ℝ := (ρ + σ) / 2

theorem lt_middle {ρ σ : ℝ} (h : ρ < σ) : ρ < middle ρ σ := by unfold middle; linarith

theorem middle_lt {ρ σ : ℝ} (h : ρ < σ) : middle ρ σ < σ := by unfold middle; linarith

def factor {ρ σ : ℝ} (h : ρ < σ) : ℝ≥0 :=
  ⟨WienerDerivativeGain.gainConstant (middle ρ σ) σ,
    (WienerDerivativeGain.gainConstant_pos (middle_lt h)).le⟩

theorem factor_coe {ρ σ : ℝ} (h : ρ < σ) :
    (factor h : ℝ) = 1 + 2 / (σ - ρ) := by
  change 1 + (σ - (ρ + σ) / 2)⁻¹ = _
  rw [show σ - (ρ + σ) / 2 = (σ - ρ) / 2 by ring, inv_div]

theorem compose_gain {ρ σ : ℝ} (h : ρ < σ) (k : ℕ) (v : E) :
    radiusOperator (lt_middle h).le (k + 1)
      (WienerDerivativeGain.operator (middle_lt h) k v) =
        WienerDerivativeGain.operator h k v := by
  apply WeightedWienerAlgebra.coefficients_injective (CircularMultiplier.weight_pos ρ (k + 1))
  rw [physical_coefficients_radiusOperator, WienerDerivativeGain.physical_coefficients_operator,
    WienerDerivativeGain.physical_coefficients_operator]

theorem exists_uniformly_convergent_subsequence_gain {ρ σ T M : ℝ} (h : ρ < σ)
    (k : ℕ) (hT : 0 ≤ T) (L : ℝ≥0) (g dg : ℕ → ℝ → E)
    (hd : ∀ n t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (g n) (dg n t) (Icc (0 : ℝ) T) t)
    (hL : ∀ n t, t ∈ Icc (0 : ℝ) T → ‖dg n t‖ ≤ L)
    (h0 : ∀ n, ‖g n 0‖ ≤ M) :
    ∃ z : Time T →ᵇ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ LipschitzWith (factor h * L) z ∧
      (∀ t, ‖z t‖ ≤ (factor h : ℝ) * (M + L * T)) ∧
      (∀ t, Summable (fun m => CircularMultiplier.weight ρ (k + 1) m *
        ‖coefficients (CircularMultiplier.weight ρ (k + 1)) (z t) m‖) ∧
        (∑' m, CircularMultiplier.weight ρ (k + 1) m *
          ‖coefficients (CircularMultiplier.weight ρ (k + 1)) (z t) m‖) = ‖z t‖) ∧
      (∀ m, TendstoUniformly (fun n (t : Time T) =>
        coefficients (CircularMultiplier.weight σ k) (g (φ n) t) m)
        (fun t => coefficients (CircularMultiplier.weight ρ (k + 1)) (z t) m) atTop) ∧
      TendstoUniformly (fun n (t : Time T) => WienerDerivativeGain.operator h k (g (φ n) t)) z atTop := by
  let B : E →L[ℂ] E := WienerDerivativeGain.operator (middle_lt h) k
  let G : ℕ → ℝ → E := fun n t => B (g n t)
  let DG : ℕ → ℝ → E := fun n t => B (dg n t)
  have hB (v : E) : ‖B v‖ ≤ (factor h : ℝ) * ‖v‖ :=
    (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (WienerDerivativeGain.norm_operator_le (middle_lt h) k) (norm_nonneg _))
  have hDG (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (G n) (DG n t) (Icc (0 : ℝ) T) t :=
    (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hd n t ht)
  have hLDG (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖DG n t‖ ≤ (factor h * L : ℝ≥0) := by
    exact (hB _).trans (by simpa only [NNReal.coe_mul] using!
      mul_le_mul_of_nonneg_left (hL n t ht) (factor h).2)
  have hG0 (n : ℕ) : ‖G n 0‖ ≤ (factor h : ℝ) * M :=
    (hB _).trans (mul_le_mul_of_nonneg_left (h0 n) (factor h).2)
  obtain ⟨z, φ, hφ, hLip, hNorm, hSum, hCoeffs, hUniform⟩ :=
    WienerTimeCompactness.exists_uniformly_convergent_subsequence
      (lt_middle h) (k + 1) hT (factor h * L) G DG hDG hLDG hG0
  refine ⟨z, φ, hφ, hLip, ?_, hSum, ?_, ?_⟩
  · intro t
    exact (hNorm t).trans_eq (by rw [NNReal.coe_mul]; ring)
  · intro m
    have heq (n : ℕ) (t : Time T) :
        coefficients (CircularMultiplier.weight (middle ρ σ) (k + 1)) (G (φ n) t) =
          coefficients (CircularMultiplier.weight σ k) (g (φ n) t) :=
      WienerDerivativeGain.physical_coefficients_operator (middle_lt h) k (g (φ n) t)
    simpa only [heq] using hCoeffs m
  · have heq (n : ℕ) (t : Time T) :
        radiusOperator (lt_middle h).le (k + 1) (G (φ n) t) =
          WienerDerivativeGain.operator h k (g (φ n) t) := compose_gain h k (g (φ n) t)
    simpa only [heq] using hUniform

end EulerLean.Patch.WienerTimeDerivativeGain
