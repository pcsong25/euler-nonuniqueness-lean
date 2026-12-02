import EulerLean.Vortex.SaddleCoordinates
import EulerLean.Vortex.ForwardChart

/-!
# Genuine uniform damping on the original source saddle box

Source PDF pp.12--13,33--34,(2.5)--(2.6),(4.7). The literal positive-root
radius and arcsine angle satisfy R<=5/4 and sin(phi)>=15/16 on the EXACT
source box. Actual formula algebra then gives a>=3/2>=lambda/2, with
lambda=2*sqrt2. No rate/lower-bound oracle or smaller source box is used.
This is a scalar spatial-coordinate fact, not an evolution or time bound.
-/

set_option autoImplicit false

noncomputable section
namespace EulerLean.Vortex.SourceSaddleRateLowerBound

private theorem rate_lower {A R φ : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hRhi : R ≤ 5/4) (hSin : (15/16 : ℝ) ≤ Real.sin φ) :
    (3/2 : ℝ) ≤ saddleRate A R φ := by
  let p := Real.sqrt (A^2+R^2)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hp2 : p^2=A^2+R^2 := Real.sq_sqrt (by positivity)
  have hpLe : p ≤ R+A := (sq_le_sq₀ hp (add_pos hR hA).le).mp (by
    rw [hp2]
    nlinarith [mul_pos hR hA])
  have hDen : R^2*shapeEnergy A R φ=R*(A^2+R^2*(Real.sin φ)^2) := by
    dsimp only [shapeEnergy]
    field_simp [hR.ne']
  have hDenLe : R^2*shapeEnergy A R φ ≤ R*p^2 := by
    rw [hDen,hp2]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.sin_sq_le_one φ) (sq_nonneg R))) hR.le
  have hDenPos : 0 < R^2*shapeEnergy A R φ := mul_pos (sq_pos_of_pos hR) (shapeEnergy_pos A R φ hA hR)
  unfold saddleRate
  apply (le_div_iff₀ hDenPos).mpr
  calc
    _ ≤ (3/2)*(R*p^2) := mul_le_mul_of_nonneg_left hDenLe (by norm_num)
    _ = ((3/2)*R)*p^2 := by ring
    _ ≤ (2*Real.sin φ)*p^2 := mul_le_mul_of_nonneg_right (by linarith only [hRhi,hSin]) (sq_nonneg p)
    _ ≤ (2*Real.sin φ)*((R+A)*p) :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hpLe hp)
        (by linarith only [hSin])
    _ = _ := by dsimp only [p];ring

theorem three_halves_le (A U V : ℝ) (hA : |A-1| ≤ 1/16)
    (hU : |U| ≤ 1/16) (hV : |V| ≤ 1/16) :
    (3/2 : ℝ) ≤ coordinateRate (A,U,V) := by
  have hA0 : 0 < A := by have hh := abs_le.mp hA;linarith
  have hXY := ChartBounds.linear_saddle_bounds U V hU hV
  have hRadius := ChartBounds.inverseRadius_bounds A ((U+V)/2) hA hXY.1
  have hRatio := ForwardChart.source_arcsin_argument_bound U V hU hV
  have hRatio2 : (((V-U)/2)/inverseRadiusRatio ((U+V)/2))^2 ≤ (2/31 : ℝ)^2 :=
    by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2/31)).mpr hRatio
  have hSin : (15/16 : ℝ) ≤ Real.sin (inverseAngle ((U+V)/2) ((V-U)/2)) := by
    simp only [inverseAngle,Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,Real.cos_arcsin]
    have hh := Real.sqrt_le_sqrt (show (15/16 : ℝ)^2 ≤
      1-(((V-U)/2)/inverseRadiusRatio ((U+V)/2))^2 by nlinarith only [hRatio2])
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤15/16)] using hh
  exact rate_lower hA0 (inverseRadius_pos _ _ hA0) hRadius.2 hSin

theorem lambda_half_le (A U V : ℝ) (hA : |A-1| ≤ 1/16)
    (hU : |U| ≤ 1/16) (hV : |V| ≤ 1/16) :
    lambda/2 ≤ coordinateRate (A,U,V) := by
  have hs : Real.sqrt 2 ≤ (3/2 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (2:ℝ) ≤ (3/2)^2 by norm_num)
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤3/2)] using h
  have hh := three_halves_le A U V hA hU hV
  dsimp only [lambda]
  linarith

end EulerLean.Vortex.SourceSaddleRateLowerBound
