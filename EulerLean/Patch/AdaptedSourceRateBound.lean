import EulerLean.Patch.AdaptedRateIntegral
import EulerLean.Patch.AdaptedSelfInteraction
import EulerLean.Patch.AdaptedRemainderMoment
import EulerLean.Patch.AdaptedTemporalMoment

/-!
# Actual selected-time source adapted-moment rate estimate

Source: the three contributions to (7.7), PDF pp.78--79. The selected
time has genuine physical centroid and angular jets. Neither an adapted
moment equation, term-integrability certificate nor desired rate bound is
assumed. The original-interval a.e. application is a separate transport
assembly. The local original scalar and the literal physical exterior
velocity are retained throughout.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedSourceRateBound

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedParameterScalar AdaptedRateDecomposition PointwiseClusterReplacement
open ActualAdaptedTimeCost HighMomentInterpolation RadialSelfMomentKernel
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genuine selected centroid jet, rather than an a.e.-time conclusion
used at an arbitrary time, gives the actual physical remainder bound. -/
theorem centered_remainder_bound_at
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (t : ℝ) (hε : ∀ j, |ε j| = 1)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x)
    (hmass : ∀ j, (∫ x : Plane, μ j t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r ell H : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ j t) r → μ j t x = 0)
    (hsep : ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hb : ∀ j, HasDerivAt (centers μ j) (centroidRate (μ j) u t) t)
    (hstream : ∀ j, perp (gradient (fun x => P (t, x)) (centers μ j t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ j t))
    (hV : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x)
    (hH : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t)) x‖ ≤ H)
    (i : ι) {x : Plane} (hx : ‖x - centers μ i t‖ < r) :
    ‖centeredRemainder ε μ u i t x‖ ≤
      ((128 + 256 * (Fintype.card ι : ℝ)) / ell ^ 3) *
        (∑ j, CorrectedEnergyStatic.variance (μ j t)) + H * CorrectedEnergyStatic.variance (μ i t) := by
  let V := ClusterVarianceDynamics.exteriorField ε μ u
  have hfield (x : Plane) : u t x =
      canonicalVelocity (ClusterEnergy.vorticity ε (fun j => μ j t)) x + V t x := by
    dsimp only [V, ClusterVarianceDynamics.exteriorField, ClusterVarianceDynamics.clusterVorticity]
    abel
  have hsrc := CentroidDynamics.sourceRate_eq_centroidRate ε μ u V h1 hTop hmass hu hspeed hfield i
  have hpoint := ClusterSourceEnergyRate.pointVelocity_eq ε μ u P t hstream i
  have hδeq : centroidDefect ε μ u P t i =
      CentroidDynamics.internalError ε μ i t + CentroidDynamics.exteriorError (μ i) V t := by
    unfold centroidDefect
    rw [← hsrc.2.2.2, CentroidDynamics.sourceRate, ← hpoint]
    abel
  have hdt : deriv (centroid (μ i)) t =
      CentroidDynamics.sourceRate ε μ (exteriorVelocity ε μ u) i t :=
    (hb i).deriv.trans hsrc.2.2.2.symm
  have heq : centeredRemainder ε μ u i t x =
      replacementError ε (fun j => μ j t) i x - centroidDefect ε μ u P t i := by
    unfold centeredRemainder
    rw [hdt]
    rw [source_remainder_eq ε μ u i t h1 hTop x, hδeq]
    abel
  have hrp := replacement_bound ε (fun j => μ j t) i hε h1 hTop hpos hmass
    hr hell hrl hs (hsep i) hx
  have hd := centroidDefect_bound_at ε μ u P t hε h1 hTop hpos hmass hu hspeed
    hr hell (by linarith) hs hsep hstream hV hH i
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add hrp.2 hd).trans_eq (by
    simp only [CorrectedEnergyStatic.variance, CorrectedEnergyStatic.center]
    ring))

/-- ONE radius and constant precede every current density, configuration,
phase, angular speed and eta. The three actual integrability certificates
and their bounds are derived from the independent analytic leaves. This
is a selected-time estimate of the natural physical material rate. -/
theorem source_uniform_rate_bound {ell r A0 Ω0 Cvar : ℝ}
    (hell : 0 < ell) (hr : 0 < r) (hrl : r ≤ ell / 16)
    (hA0 : 0 ≤ A0) (hΩ0 : 0 ≤ Ω0) (hCvar : 0 ≤ Cvar) :
    ∃ R > 0, R ≤ r / 2 ∧ R ≤ ell / 32 ∧ R ≤ 1 ∧ ∃ C > 0,
      ∀ (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
        (P : ℝ × Plane → ℝ) (c a : ℝ → Plane) (θ Ω : ℝ → ℝ) (t η A B H U : ℝ),
        (∀ j, |ε j| = 1) → (∀ j, MemLp (μ j t) 1 volume) →
        (∀ j, MemLp (μ j t) ⊤ volume) →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x) →
        (∀ j, (∫ x : Plane, μ j t x) = 1) → AEStronglyMeasurable (u t) volume →
        (∀ x, ‖u t x‖ ≤ U) → 0 ≤ η → η ≤ 1 → 0 ≤ A → A ≤ A0 → 0 ≤ B → 0 ≤ H →
        |Ω t| ≤ Ω0 →
        (∀ j, ∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (centers μ j t) R → μ j t x = 0) →
        (∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖) →
        (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2 →
        (∀ j, HasDerivAt (centers μ j) (centroidRate (μ j) u t) t) →
        HasDerivAt θ (Ω t) t → HasDerivAt Ω (deriv Ω t) t →
        ∀ (I : ι → Set ℝ), (∀ j, IsOpen (I j)) → (∀ j, t ∈ I j) →
        (∀ j, ContDiffOn ℝ (⊤ : ℕ∞)
          (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
          (I j ×ˢ Metric.ball (centers μ j t) (2 * r))) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r), ContDiffAt ℝ 3 P (s, x)) →
        (∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
          perp (gradient (fun z => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x) →
        (∀ j x, ‖x - centers μ j t‖ < 2 * r →
          ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A) →
        (∀ j x, ‖x - centers μ j t‖ < 2 * r →
          ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
            (PointEnergyVelocity.pointVelocity ε (centers μ) P t j) (t, x)‖ ≤ B) →
        (∀ j x, ‖x - centers μ j t‖ < 2 * r →
          ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H) →
        ∀ i : ι,
          let ν := CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t)
          let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
          let m := adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t)
          let α := parameterPath (centers μ) θ Ω
          Integrable (fun x : Plane => μ i t x *
            fderiv ℝ (scalar ε i P) (α t, x) (deriv α t, u t x)) volume ∧
          Integrable (fun y : Plane => ν y * adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12 y) volume ∧
          0 ≤ m ∧
          |ParameterScalarTransport.rate (scalar ε i P) α (μ i) u t| ≤
            C * η * (1 + η * H) * m ^ (7 / 8 : ℝ) +
              C * cost η A B H (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t) * m := by
  obtain ⟨Rs, hRs, hRsr, hRsell, Cs, hCs, hSelf⟩ :=
    AdaptedSelfInteraction.source_uniform_self_bound (ι := ι) hell hr hrl hA0 hΩ0
  obtain ⟨Rr, hRr, hRrr, hRrell, hRr1, Cr, hCr, hRem⟩ :=
    AdaptedRemainderMoment.source_uniform_remainder_bound (ι := ι) hell hr hrl hA0 hΩ0
  let R := min (Rs / 2) Rr
  let L := (128 + 256 * (Fintype.card ι : ℝ)) / ell ^ 3
  let Crem := Cvar * (L + 1)
  let Ct := boundConstant (Fintype.card ι) ell Cvar
  let C := 1 + Cs * Real.sqrt Cvar + Cr * Crem + 24 * Ct
  have hR : 0 < R := lt_min (half_pos hRs) hRr
  have hRRr : R ≤ Rr := min_le_right _ _
  have hRRs : R < Rs := (min_le_left _ _).trans_lt (half_lt_self hRs)
  have hRr' : R < r := lt_of_le_of_lt (hRRr.trans hRrr) (half_lt_self hr)
  have hR1 : R ≤ 1 := hRRr.trans hRr1
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hCrem : 0 ≤ Crem := mul_nonneg hCvar (by linarith)
  have hCt : 0 ≤ Ct := boundConstant_nonneg (Nat.cast_nonneg _) hell hCvar
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCself : Cs * Real.sqrt Cvar + Cr * Crem ≤ C := by dsimp only [C]; linarith
  have hCtime : 24 * Ct ≤ C := by
    dsimp only [C]
    have hs0 := mul_nonneg hCs.le (Real.sqrt_nonneg Cvar)
    have hr0 := mul_nonneg hCr.le hCrem
    linarith
  refine ⟨R, hR, hRRr.trans hRrr, hRRr.trans hRrell, hR1, C, hC, ?_⟩
  intro ε μ u P c a θ Ω t η A B H U hε h1 hTop hpos hmass hu hspeed
    hη hη1 hA hAA0 hB hH hΩ0' hsR hsep hvar hb hθ hΩ I hI htI hV hP hstream hDA hDB hDH i
  let ν := CenteredRotatingDensity.density (μ i t) (centers μ i t) (θ t)
  let S := regularPointStream ε (fun j => centers μ j t) i (fun x => P (t, x))
  let F := adaptedPower S (centers μ i t) (θ t) (ε i) (Ω t) 12
  let m := adaptedMoment ν S (centers μ i t) (θ t) (ε i) (Ω t)
  let k := cost η A B H (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t)
  let W := IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t)
  have hν1 : MemLp ν 1 volume := (CenteredRotatingDensity.memLp_density_iff _ _ _ _).mpr (h1 i)
  have hνTop : MemLp ν ⊤ volume := (CenteredRotatingDensity.memLp_density_iff _ _ _ _).mpr (hTop i)
  have hνpos : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν y :=
    (CenteredRotatingDensity.coordinates_measurePreserving (centers μ i t) (θ t)).quasiMeasurePreserving.ae (hpos i)
  have hνmass : (∫ y : Plane, ν y) = 1 := (CenteredRotatingDensity.mass_one (h1 i) (hmass i) _ _).2
  have hνs : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) R → ν y = 0 :=
    CenteredRotatingDensity.ae_support_closedBall (hsR i) (θ t)
  have hνsr : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (0 : Plane) Rr → ν y = 0 := by
    filter_upwards [hνs] with y hy
    exact fun hn => hy (fun hin => hn (Metric.closedBall_subset_closedBall hRRr hin))
  have hνss : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.ball (0 : Plane) Rs → ν y = 0 := by
    filter_upwards [hνs] with y hy
    intro hn
    apply hy
    intro hin
    exact hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRRs))
  have hs (j : ι) : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ j t) r → μ j t x = 0 := by
    filter_upwards [hsR j] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hRr')))
  have hlocal (j : ι) (x : Plane) (hx : ‖x - centers μ j t‖ < 2 * r) : ContDiffAt ℝ 3 P (t, x) :=
    hP j t (htI j) x (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  have hspatial (j : ι) (x : Plane) (hx : ‖x - centers μ j t‖ < 2 * r) :
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x := by
    have hh := (hV j).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨htI j, hy⟩)
    exact (hh.contDiffAt (Metric.isOpen_ball.mem_nhds
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hΨ2 (x : Plane) (hx : ‖x - centers μ i t‖ < 2 * r) :
      ContDiffAt ℝ 2 (fun z => P (t, z)) x :=
    ((hlocal i x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
  have hΨ3 (x : Plane) (hx : ‖x - centers μ i t‖ < 2 * r) :
      ContDiffAt ℝ 3 (fun z => P (t, z)) x :=
    (hlocal i x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hΨH (x : Plane) (hx : ‖x - centers μ i t‖ < 2 * r) :
      ‖secondDerivative (fun z => P (t, z)) x‖ ≤ A0 := by
    rw [ActualAdaptedTimeBounds.norm_secondDerivative_slice Metric.isOpen_ball
      (hstream i t (htI i)) (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
      ((hspatial i x hx).differentiableAt (by norm_num))]
    exact (hDA i x hx).trans hAA0
  have hself := hSelf ε (fun j => centers μ j t) i (fun x => P (t, x)) ν (θ t) (Ω t)
    hε (hsep i) hΨ2 hΨH hΩ0' hν1 hνTop hνpos hνmass hνss
  have hrem := hRem ε (fun j => centers μ j t) i (fun x => P (t, x)) ν (θ t) (Ω t)
    hε (hsep i) hΨ3 hΨH hΩ0' hν1 hνTop hνpos hνmass hνsr
  have htemporal := AdaptedTemporalMoment.actual_integral_bound_at ε μ u P c a θ Ω t
    hε h1 hTop hpos hmass hu hspeed hr hell hrl hCvar hA hB hH hs hsep hvar hb hθ hΩ
    I hI htI hV hP hstream hDA hDB hDH i hR hRr' hR1 (hsR i)
  have hI0 (j : ι) : 0 ≤ CorrectedEnergyStatic.variance (μ j t) :=
    integral_nonneg_of_ae ((hpos j).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIi (j : ι) : CorrectedEnergyStatic.variance (μ j t) ≤ Cvar * η ^ 2 :=
    (Finset.single_le_sum (fun j _ => hI0 j) (Finset.mem_univ j)).trans hvar
  have hcenterStream (j : ι) : perp (gradient (fun x => P (t, x)) (centers μ j t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ j t) :=
    hstream j t (htI j) _ (Metric.mem_ball_self (by positivity))
  have hWE : ∀ᵐ y ∂(volume : Measure Plane), ν y ≠ 0 → ‖W y‖ ≤ Crem * η ^ 2 * (1 + H) := by
    filter_upwards [hνs] with y hy
    intro hne
    have hyn : ‖y‖ < r :=
      (show ‖y‖ ≤ R from by simpa only [Metric.mem_closedBall, dist_zero_right] using
        (show y ∈ Metric.closedBall (0 : Plane) R from by_contra fun hn => hne (hy hn))).trans_lt hRr'
    have hxy : ‖CenteredRotatingDensity.coordinates (centers μ i t) (θ t) y - centers μ i t‖ < r := by
      simpa only [CenteredRotatingDensity.norm_coordinates_sub] using hyn
    change ‖IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t) y‖ ≤ _
    rw [IntervalClusterRemainder.norm_rotatedRemainder]
    have hh := centered_remainder_bound_at ε μ u P t hε h1 hTop hpos hmass hu hspeed
      hr hell hrl hs hsep hb hcenterStream hspatial hDH i hxy
    calc
      _ ≤ L * (∑ j, CorrectedEnergyStatic.variance (μ j t)) + H * CorrectedEnergyStatic.variance (μ i t) := hh
      _ ≤ L * (Cvar * η ^ 2) + H * (Cvar * η ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hvar hL) (mul_le_mul_of_nonneg_left (hIi i) hH)
      _ = (L + H) * (Cvar * η ^ 2) := by ring
      _ ≤ ((L + 1) * (1 + H)) * (Cvar * η ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hL hH]) (by positivity)
      _ = _ := by dsimp only [Crem]; ring
  have hWI : AEStronglyMeasurable W volume :=
    IntervalClusterRemainder.aestronglyMeasurable_rotatedRemainder ε μ u i t (θ t) h1 hu
  have hremBound := hrem.2.2.2 W (Crem * η ^ 2 * (1 + H)) (by positivity) hWI hWE
  have hremFinal := hremBound.2.2.2.2 Crem η H hCrem hη hη1 hH rfl
  have hqeq : (fun y : Plane => ν y *
      (24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε (centers μ) θ Ω P i s y) t)) =ᵐ[volume]
      fun y : Plane => ν y * (24 * F y * timeRate ε μ u P c a θ Ω i t y) := by
    filter_upwards [hνs] with y hy
    by_cases hin : y ∈ Metric.closedBall (0 : Plane) R
    · have hyn : ‖y‖ < r :=
        (show ‖y‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hin).trans_lt hRr'
      rw [(time_bound_at ε μ u P c a θ Ω t hε h1 hTop hpos hmass hu hspeed hr hell hrl hCvar
        hA hB hH hs hsep hvar hb hθ hΩ I hI htI hV hP hstream hDA hDB hDH i hyn).1.deriv]
    · simp only [hy hin, zero_mul]
  have hqI := htemporal.2.1.congr hqeq.symm
  have hqIntegral := integral_congr_ae hqeq
  have hεne : ε i ≠ 0 := by
    intro hz
    have hh := hε i
    norm_num only [hz, abs_zero, zero_ne_one] at hh
  have hselfBare : Integrable (fun y : Plane => ν y * fderiv ℝ F y (canonicalVelocity ν y - kernel y)) volume := by
    have hh := hself.2.2.1.const_mul (ε i)⁻¹
    apply hh.congr
    filter_upwards [] with y
    simp only [map_smul, smul_eq_mul]
    field_simp
    rfl
  have hbase (j : ι) (hji : j ≠ i) : centers μ i t ≠ centers μ j t :=
    sub_ne_zero.mp (norm_pos_iff.mp (hell.trans_le (hsep i j hji)))
  have hfar (y : Plane) (hy : ‖y‖ < r) (j : ι) (hji : j ≠ i) :
      CenteredRotatingDensity.coordinates (centers μ i t) (θ t) y ≠ centers μ j t := by
    have ha := AdaptedInteractionTimeBounds.separated_add_lower hell (hsep i j hji)
      (show ‖rotation (Circle.exp (θ t)) y‖ ≤ ell / 2 by
        rw [LinearIsometryEquiv.norm_map]; exact hy.le.trans (by linarith))
    apply sub_ne_zero.mp
    apply norm_pos_iff.mp
    have he : CenteredRotatingDensity.coordinates (centers μ i t) (θ t) y - centers μ j t =
        (centers μ i t - centers μ j t) + rotation (Circle.exp (θ t)) y := by
      rw [CenteredRotatingDensity.coordinates_apply]; abel
    rw [he]
    exact (by linarith : 0 < ell / 2).trans_le ha
  have hrate := AdaptedRateIntegral.rate_eq_three_integrals ε μ u i hr hRr'
    (fun j => (hb j).differentiableAt.hasDerivAt) hθ hΩ hεne (h1 i) (hTop i) (hsR i) hbase hfar
    (fun x hx => hlocal i x (by change ‖x - centers μ i t‖ < r at hx; linarith))
    (fun x hx => hstream i t (htI i) x (by simpa only [Metric.mem_ball, dist_eq_norm] using
      (show ‖x - centers μ i t‖ < 2 * r by change ‖x - centers μ i t‖ < r at hx; linarith)))
      hselfBare hqI hremBound.1
  have hM2 : radialMoment ν 2 = CorrectedEnergyStatic.variance (μ i t) :=
    (CenteredRotatingDensity.second_moment_eq_variance (hTop i) (hsR i) (θ t)).2
  have hroot : Real.sqrt (radialMoment ν 2) ≤ Real.sqrt Cvar * η := by
    rw [hM2]
    calc
      _ ≤ Real.sqrt (Cvar * η ^ 2) := Real.sqrt_le_sqrt (hIi i)
      _ = _ := by rw [Real.sqrt_mul hCvar, Real.sqrt_sq_eq_abs, abs_of_nonneg hη]
  have hm : 0 ≤ m := hself.2.1
  have hmp : 0 ≤ m ^ (7 / 8 : ℝ) := Real.rpow_nonneg hm _
  have hk : 0 ≤ k := by
    dsimp only [k, cost]
    have hW := (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg
    positivity
  have hselfBound : |ε i * (∫ y : Plane, ν y * fderiv ℝ F y (canonicalVelocity ν y - kernel y))| ≤
      Cs * Real.sqrt Cvar * η * (1 + η * H) * m ^ (7 / 8 : ℝ) := by
    have he : (∫ y : Plane, ν y * fderiv ℝ F y (ε i • (canonicalVelocity ν y - kernel y))) =
        ε i * (∫ y : Plane, ν y * fderiv ℝ F y (canonicalVelocity ν y - kernel y)) := by
      simp_rw [map_smul, smul_eq_mul, mul_left_comm (ν _) (ε i)]
      exact integral_const_mul _ _
    rw [← he]
    calc
      _ ≤ Cs * Real.sqrt (radialMoment ν 2) * m ^ (7 / 8 : ℝ) := hself.2.2.2
      _ ≤ Cs * (Real.sqrt Cvar * η) * m ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hCs.le) hmp
      _ = (Cs * Real.sqrt Cvar * η) * m ^ (7 / 8 : ℝ) := by ring
      _ ≤ ((Cs * Real.sqrt Cvar * η) * (1 + η * H)) * m ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg hCs.le (Real.sqrt_nonneg _)) hη)
          (by linarith [mul_nonneg hη hH])) hmp
      _ = _ := by ring
  have htimeBound : |∫ y : Plane, ν y *
      (24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε (centers μ) θ Ω P i s y) t)| ≤
      24 * Ct * k * m := by
    rw [hqIntegral]
    exact htemporal.2.2.2.2
  have hrateEq : ParameterScalarTransport.rate (scalar ε i P) (parameterPath (centers μ) θ Ω) (μ i) u t =
      ε i * (∫ y : Plane, ν y * fderiv ℝ F y (canonicalVelocity ν y - kernel y)) +
      (∫ y : Plane, ν y * (24 * F y *
        deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε (centers μ) θ Ω P i s y) t)) +
      ∫ y : Plane, ν y * fderiv ℝ F y (W y) := hrate.2
  refine ⟨hrate.1, hself.1, hm, ?_⟩
  change |ParameterScalarTransport.rate (scalar ε i P) (parameterPath (centers μ) θ Ω) (μ i) u t| ≤
    C * η * (1 + η * H) * m ^ (7 / 8 : ℝ) + C * k * m
  rw [hrateEq]
  calc
    _ ≤ |ε i * (∫ y : Plane, ν y * fderiv ℝ F y (canonicalVelocity ν y - kernel y))| +
        |∫ y : Plane, ν y * (24 * F y *
          deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε (centers μ) θ Ω P i s y) t)| +
        |∫ y : Plane, ν y * fderiv ℝ F y (W y)| := (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Cs * Real.sqrt Cvar * η * (1 + η * H) * m ^ (7 / 8 : ℝ) +
        24 * Ct * k * m + (Cr * Crem) * η * (1 + η * H) * m ^ (7 / 8 : ℝ) :=
      add_le_add (add_le_add hselfBound htimeBound) hremFinal
    _ = (Cs * Real.sqrt Cvar + Cr * Crem) * (η * (1 + η * H) * m ^ (7 / 8 : ℝ)) +
        (24 * Ct) * (k * m) := by ring
    _ ≤ C * (η * (1 + η * H) * m ^ (7 / 8 : ℝ)) + C * (k * m) :=
      add_le_add (mul_le_mul_of_nonneg_right hCself (by positivity))
        (mul_le_mul_of_nonneg_right hCtime (mul_nonneg hk hm))
    _ = _ := by ring

end EulerLean.Patch.AdaptedSourceRateBound
