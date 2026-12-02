import EulerLean.Patch.InitialClusterEnergy
import EulerLean.Patch.SupportComparisonBarrier

/-!
# Literal translated disks satisfy the source initial concentration data

Source PDF pp.23--24,75--80. Existing translation and polar integration
give the TRUE centered24 L1/value before the Cinit=2 inequalities. The
support is the literal OPEN-disk FUNCTION support, not a false open
essential/closed support assertion. All Lp/mass/height/rearrangement and
actual normalized transports remain in their existing producers.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TranslatedDiskInitialConcentration
open Set Filter MeasureTheory CorrectedEnergyStatic InitialClusterEnergy

theorem moment_twenty_four {η : ℝ} (hη : 0<η) (b : Plane) :
    Integrable (fun x:Plane=>translatedDensity η b x*‖x-center (translatedDensity η b)‖^24) volume ∧
      (∫ x:Plane,translatedDensity η b x*‖x-center (translatedDensity η b)‖^24)=η^24/13 := by
  have hF : Continuous (fun x:Plane=>‖x-b‖^24):=(continuous_id.sub continuous_const).norm.pow 24
  rw [center_translatedDensity hη]
  refine ⟨by simpa only [smul_eq_mul] using integrable_weighted_translated η b hF,?_⟩
  change (∫ x:Plane,translatedDensity η b x • ‖x-b‖^24)=_
  rw [integral_weighted_translated η b hF]
  simpa only [add_sub_cancel_right,smul_eq_mul] using (DiskDensity.moment_twenty_four hη).2

theorem source_bounds {η : ℝ} (hη : 0<η) (hη1 : η≤1) (b : Plane) :
    variance (translatedDensity η b)+deficit η (translatedDensity η b)≤2*η^2 ∧
      Integrable (fun x:Plane=>translatedDensity η b x*‖x-center (translatedDensity η b)‖^24) volume ∧
      0≤(∫ x:Plane,translatedDensity η b x*‖x-center (translatedDensity η b)‖^24) ∧
      (∫ x:Plane,translatedDensity η b x*‖x-center (translatedDensity η b)‖^24)≤2*η^8 ∧
      Function.support (translatedDensity η b)=Metric.ball (center (translatedDensity η b)) η ∧
      ∀ spre:ℝ,0≤spre →
        (∫ x:Plane,translatedDensity η b x*‖x-center (translatedDensity η b)‖^24)≤2*(η*(1+spre))^8 ∧
        ∀ x:Plane,x∉Metric.closedBall (center (translatedDensity η b))
          (2*SupportScale.polynomialRadius η spre) → translatedDensity η b x=0 := by
  have hM:=moment_twenty_four hη b
  have hP : η^24≤η^8:=pow_le_pow_of_le_one hη.le hη1 (by norm_num : (8:ℕ)≤24)
  have hBound : (∫ x:Plane,translatedDensity η b x*‖x-center (translatedDensity η b)‖^24)≤2*η^8:=by
    rw [hM.2]
    nlinarith only [hP,pow_nonneg hη.le 24,pow_nonneg hη.le 8]
  refine ⟨?_,hM.1,?_,hBound,?_,?_⟩
  · rw [(variance_translatedDensity hη b).2,deficit_translatedDensity]
    nlinarith only [sq_nonneg η]
  · rw [hM.2]
    positivity
  · rw [center_translatedDensity hη]
    exact support_translatedDensity hη b
  · intro spre hpre
    have hPoly:=SupportComparisonBarrier.core_le_polynomialRadius hη hη1 hpre
    have hηpre : η≤η*(1+spre):=by nlinarith only [mul_nonneg hη.le hpre]
    refine ⟨hBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hηpre 8) (by norm_num)),?_⟩
    intro x hx
    apply translatedDensity_zero_of_notMem
    intro hxin
    apply hx
    rw [center_translatedDensity hη]
    exact Metric.closedBall_subset_closedBall (by linarith only [hPoly,hη]) (Metric.ball_subset_closedBall hxin)

end EulerLean.Patch.TranslatedDiskInitialConcentration
