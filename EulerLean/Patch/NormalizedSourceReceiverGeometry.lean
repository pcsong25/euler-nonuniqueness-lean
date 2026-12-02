import EulerLean.Patch.NonselfCentroidBallSpatial
import EulerLean.Scales.ConcentricMarginParameters

/-!
# One original large scale for normalized source receivers at every index

Source PDF pp.23--24,30--32. Existing Gaussian d_n<=h*R_n and the EXISTING
one-L parameter choice give STRICT 4*d_n*r<delta*R_n simultaneously for
ALL indices, while retaining every previous scale, variance, distance,
summable-time and reference-box margin. The single L is fixed BEFORE any
cutoff, physical history, time, receiver or phase. No new limit or scale
exponent is introduced.

Actual stopped center localization and the triangle inequality then put
EVERY normalized CLOSED4r receiver, after the original x=d_n*y map,
inside the physical OPEN doubled configuration ball. This is the genuine
spatial margin needed for the source's 4r field and smaller material
receivers. Only the existing scalar radius lemma is reused from the
nonself module; no nonself velocity or same-index companion is inserted
into the REMOTE source field. Actual stopped localization remains honest
input. No simultaneous geometry, crossings, concentration or history is
assumed as a conclusion of this geometric dependency.
-/

noncomputable section
namespace EulerLean.Patch.NormalizedSourceReceiverGeometry
open Set

theorem physical_radius_margin {q L r δ : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hδ : 0 < δ) (hMargin : Scales.h L*(8*r)/2 ≤ δ/2) (n : ℕ) :
    4*(Scales.d q L n*r) < δ*Scales.R L n := by
  have hm : Scales.h L*(16*r)/4 ≤ δ/2 := by nlinarith only [hMargin]
  have hh := NonselfCentroidBallSpatial.observation_radius_le hq hL
    (by positivity : 0 ≤ 16*r) hm n
  nlinarith only [hh,mul_pos hδ (Scales.R_pos L n)]

theorem exists_one_large_L {q B ε δ r : ℝ} (hq : 3 ≤ q) (hB : 0 ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 ≤ r) (degrees : Finset ℕ) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧
      (∀ n : ℕ, 4*(Scales.d q L n*r) < δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m ∈ degrees, Scales.varianceMarginSup q L m < ε) ∧ Scales.distanceMarginSup q L < ε ∧
      (∑' n : ℕ, Scales.tau q L n*(1+Scales.ell q L n)) < ε ∧
      (∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) := by
  obtain ⟨L,hLower,hL8,hL2,hMargin,hMargins,hVariance,hDistance,hTime,hBox⟩ :=
    Scales.ConcentricMarginParameters.exists_one_large_L hq hB hε (half_pos hδ) (8*r) degrees L₀
  exact ⟨L,hLower,hL8,hL2,
    physical_radius_margin hq (Scales.L_pos_of_log_eight_le hL8).le hr hδ hMargin,
    hMargins,hVariance,hDistance,hTime,hBox⟩

theorem normalized_receiver_mem {q L δ r : ℝ} (n : ℕ) (Z b y : Plane)
    (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    (hb : b ∈ Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hy : y ∈ Metric.closedBall ((Scales.d q L n)⁻¹ • b) (4*r)) :
    Scales.d q L n • y ∈ Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n) := by
  have he : Scales.d q L n • y-b = Scales.d q L n • (y-(Scales.d q L n)⁻¹ • b) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ (Scales.d_pos q L n).ne',one_smul]
  have hdy : dist (Scales.d q L n • y) b ≤ 4*(Scales.d q L n*r) := by
    rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (Scales.d_pos q L n).le]
    have hh := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) (Scales.d_pos q L n).le
    rw [dist_eq_norm] at hh
    nlinarith only [hh]
  apply Metric.mem_ball.mpr
  have htri := dist_triangle (Scales.d q L n • y) b (Z+(Scales.R L n : Plane))
  have hb' := Metric.mem_closedBall.mp hb
  linarith only [htri,hdy,hb',hMargin]

end EulerLean.Patch.NormalizedSourceReceiverGeometry
