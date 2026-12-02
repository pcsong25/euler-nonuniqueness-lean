import EulerLean.Vortex.ConfigurationField
import EulerLean.Foundation.KernelCancellation

/-!
# Actual neutral-pair equations for arbitrary four-vortex configurations

Source: Proposition 2.2, PDF pp. 15–16. Pair one contains labels `(0,2)`;
pair two contains labels `(1,3)`. The mutual velocity `-K(d)` is common to
both endpoints of each pair and cancels from the vector equation. No central
symmetry, centroid constraint, or trajectory estimate is imposed.
-/

noncomputable section

namespace EulerLean.Vortex.GeneralPairs

open ConfigurationField

def d₁ (y : Configuration) : Plane := y 0 - y 2
def d₂ (y : Configuration) : Plane := y 1 - y 3
def m₁ (y : Configuration) : Plane := (y 0 + y 2) / 2
def m₂ (y : Configuration) : Plane := (y 1 + y 3) / 2
def q (y : Configuration) : Plane := m₁ y - m₂ y

/-- The exact mixed second difference in the pair-vector equation. -/
def vectorRate (Q d e : Plane) : Plane :=
  kernel (Q + (d - e) / 2) + kernel (Q - (d - e) / 2) -
    kernel (Q + (d + e) / 2) - kernel (Q - (d + e) / 2)

/-- The exact first-difference correction to the pair's common mutual velocity. -/
def midpointCorrection (Q d e : Plane) : Plane :=
  (kernel (Q + (d - e) / 2) - kernel (Q + (d + e) / 2) +
    kernel (Q - (d + e) / 2) - kernel (Q - (d - e) / 2)) / 2

theorem firstPositive_row (y : Configuration) :
    field y 0 = -kernel (d₁ y) + kernel (q y + (d₁ y - d₂ y) / 2) -
      kernel (q y + (d₁ y + d₂ y) / 2) := by
  have ha : y 0 - y 1 = q y + (d₁ y - d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have hb : y 0 - y 3 = q y + (d₁ y + d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  rw [field_zero, ha, hb]
  change _ = -kernel (y 0 - y 2) + _ - _
  abel

theorem firstNegative_row (y : Configuration) :
    field y 2 = -kernel (d₁ y) + kernel (q y - (d₁ y + d₂ y) / 2) -
      kernel (q y - (d₁ y - d₂ y) / 2) := by
  have ha : y 2 - y 1 = q y - (d₁ y + d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have hb : y 2 - y 3 = q y - (d₁ y - d₂ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  rw [field_two, ha, hb, kernel_sub_reverse (y 0) (y 2)]
  rfl

theorem secondPositive_row (y : Configuration) :
    field y 1 = -kernel (d₂ y) + kernel (-q y + (d₂ y - d₁ y) / 2) -
      kernel (-q y + (d₂ y + d₁ y) / 2) := by
  have ha : y 1 - y 0 = -q y + (d₂ y - d₁ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have hb : y 1 - y 2 = -q y + (d₂ y + d₁ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  rw [field_one, ha, hb]
  change _ = -kernel (y 1 - y 3) + _ - _
  abel

theorem secondNegative_row (y : Configuration) :
    field y 3 = -kernel (d₂ y) + kernel (-q y - (d₂ y + d₁ y) / 2) -
      kernel (-q y - (d₂ y - d₁ y) / 2) := by
  have ha : y 3 - y 0 = -q y - (d₂ y + d₁ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  have hb : y 3 - y 2 = -q y - (d₂ y - d₁ y) / 2 := by unfold q m₁ m₂ d₁ d₂; ring
  rw [field_three, ha, hb, kernel_sub_reverse (y 1) (y 3)]
  change _ = -kernel (y 1 - y 3) + _ - _
  abel

theorem d₁_field (y : Configuration) : d₁ (field y) = vectorRate (q y) (d₁ y) (d₂ y) := by
  change field y 0 - field y 2 = _
  rw [firstPositive_row, firstNegative_row]
  unfold vectorRate
  abel

theorem d₂_field (y : Configuration) : d₂ (field y) = vectorRate (-q y) (d₂ y) (d₁ y) := by
  change field y 1 - field y 3 = _
  rw [secondPositive_row, secondNegative_row]
  unfold vectorRate
  abel

theorem m₁_field (y : Configuration) :
    m₁ (field y) = -kernel (d₁ y) + midpointCorrection (q y) (d₁ y) (d₂ y) := by
  unfold m₁
  rw [firstPositive_row, firstNegative_row]
  unfold midpointCorrection
  ring

theorem m₂_field (y : Configuration) :
    m₂ (field y) = -kernel (d₂ y) + midpointCorrection (-q y) (d₂ y) (d₁ y) := by
  unfold m₂
  rw [secondPositive_row, secondNegative_row]
  unfold midpointCorrection
  ring

theorem q_field (y : Configuration) :
    q (field y) = -kernel (d₁ y) + kernel (d₂ y) +
      midpointCorrection (q y) (d₁ y) (d₂ y) - midpointCorrection (-q y) (d₂ y) (d₁ y) := by
  rw [q, m₁_field, m₂_field]
  abel

/-- This exact extra cancellation is the signed-impulse law in pair coordinates. -/
theorem d₂_field_eq_neg_d₁_field (y : Configuration) : d₂ (field y) = -d₁ (field y) := by
  have h := signedImpulse_field y
  rw [signedImpulse_eq] at h
  unfold d₁ d₂
  linear_combination h

theorem hasDerivAt_d₁ {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => d₁ (y s)) (vectorRate (q (y t)) (d₁ (y t)) (d₂ (y t))) t := by
  simpa only [d₁, Pi.sub_def] using
    ((hasDerivAt_pi.mp hy 0).sub (hasDerivAt_pi.mp hy 2)).congr_deriv (d₁_field (y t))

theorem hasDerivAt_d₂ {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => d₂ (y s)) (vectorRate (-q (y t)) (d₂ (y t)) (d₁ (y t))) t := by
  simpa only [d₂, Pi.sub_def] using
    ((hasDerivAt_pi.mp hy 1).sub (hasDerivAt_pi.mp hy 3)).congr_deriv (d₂_field (y t))

theorem hasDerivAt_m₁ {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => m₁ (y s))
      (-kernel (d₁ (y t)) + midpointCorrection (q (y t)) (d₁ (y t)) (d₂ (y t))) t := by
  have h := ((hasDerivAt_pi.mp hy 0).add (hasDerivAt_pi.mp hy 2)).div_const (2 : ℂ)
  simpa only [m₁, Pi.add_def] using h.congr_deriv (m₁_field (y t))

theorem hasDerivAt_m₂ {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => m₂ (y s))
      (-kernel (d₂ (y t)) + midpointCorrection (-q (y t)) (d₂ (y t)) (d₁ (y t))) t := by
  have h := ((hasDerivAt_pi.mp hy 1).add (hasDerivAt_pi.mp hy 3)).div_const (2 : ℂ)
  simpa only [m₂, Pi.add_def] using h.congr_deriv (m₂_field (y t))

theorem hasDerivAt_q {y : ℝ → Configuration} {t : ℝ}
    (hy : HasDerivAt y (field (y t)) t) :
    HasDerivAt (fun s => q (y s))
      (-kernel (d₁ (y t)) + kernel (d₂ (y t)) +
        midpointCorrection (q (y t)) (d₁ (y t)) (d₂ (y t)) -
        midpointCorrection (-q (y t)) (d₂ (y t)) (d₁ (y t))) t := by
  have h := (hasDerivAt_m₁ hy).sub (hasDerivAt_m₂ hy)
  change HasDerivAt (fun s => m₁ (y s) - m₂ (y s)) _ t
  apply HasDerivAt.congr_deriv (by simpa only [Pi.sub_def] using h)
  ring

theorem vectorRate_eq_second_differences (Q d e : Plane) :
    vectorRate Q d e =
      (kernel (Q + (d - e) / 2) - 2 * kernel Q + kernel (Q - (d - e) / 2)) -
      (kernel (Q + (d + e) / 2) - 2 * kernel Q + kernel (Q - (d + e) / 2)) := by
  unfold vectorRate
  abel

theorem midpointCorrection_eq_symmetric_differences (Q d e : Plane) :
    midpointCorrection Q d e =
      ((kernel (Q + (d - e) / 2) - kernel (Q - (d - e) / 2)) -
        (kernel (Q + (d + e) / 2) - kernel (Q - (d + e) / 2))) / 2 := by
  unfold midpointCorrection
  ring

/-- Cubic decay of the actual general pair-vector field from kernel cancellation. -/
theorem norm_vectorRate_le {Q d e : Plane} {r : ℝ} (hr : 0 < r) (hQ : r ≤ ‖Q‖)
    (hpa : r ≤ ‖Q + (d - e) / 2‖) (hma : r ≤ ‖Q - (d - e) / 2‖)
    (hpb : r ≤ ‖Q + (d + e) / 2‖) (hmb : r ≤ ‖Q - (d + e) / 2‖) :
    ‖vectorRate Q d e‖ ≤ 2 * (‖(d - e) / 2‖ ^ 2 + ‖(d + e) / 2‖ ^ 2) / r ^ 3 := by
  rw [vectorRate_eq_second_differences]
  calc
    _ ≤ ‖kernel (Q + (d - e) / 2) - 2 * kernel Q + kernel (Q - (d - e) / 2)‖ +
        ‖kernel (Q + (d + e) / 2) - 2 * kernel Q + kernel (Q - (d + e) / 2)‖ :=
      norm_sub_le _ _
    _ ≤ 2 * ‖(d - e) / 2‖ ^ 2 / r ^ 3 + 2 * ‖(d + e) / 2‖ ^ 2 / r ^ 3 :=
      add_le_add (norm_kernel_second_difference_le hr hQ hpa hma)
        (norm_kernel_second_difference_le hr hQ hpb hmb)
    _ = _ := by ring

/-- Quadratic decay of the correction to the actual common mutual velocity. -/
theorem norm_midpointCorrection_le {Q d e : Plane} {r : ℝ} (hr : 0 < r)
    (hpa : r ≤ ‖Q + (d - e) / 2‖) (hma : r ≤ ‖Q - (d - e) / 2‖)
    (hpb : r ≤ ‖Q + (d + e) / 2‖) (hmb : r ≤ ‖Q - (d + e) / 2‖) :
    ‖midpointCorrection Q d e‖ ≤ (‖(d - e) / 2‖ + ‖(d + e) / 2‖) / r ^ 2 := by
  rw [midpointCorrection_eq_symmetric_differences, norm_div]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (‖kernel (Q + (d - e) / 2) - kernel (Q - (d - e) / 2)‖ +
        ‖kernel (Q + (d + e) / 2) - kernel (Q - (d + e) / 2)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ (2 * ‖(d - e) / 2‖ / r ^ 2 + 2 * ‖(d + e) / 2‖ / r ^ 2) / 2 :=
      div_le_div_of_nonneg_right
        (add_le_add (norm_kernel_symmetric_difference_le hr hpa hma)
          (norm_kernel_symmetric_difference_le hr hpb hmb)) (by norm_num)
    _ = _ := by ring

end EulerLean.Vortex.GeneralPairs
