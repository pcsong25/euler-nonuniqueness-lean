import EulerLean.Patch.ActualAdaptedTimeBounds
import EulerLean.Patch.IntervalClusterEnergy
import EulerLean.Patch.PointwiseClusterReplacement
import EulerLean.Patch.RigidEnergyRateEstimate

/-!
# Actual centroid defects in the original adapted temporal cost

Source: PDF page 78. The centroid defect is the ACTUAL velocity average
minus the ACTUAL point velocity. Actual averaging estimates and a supplied
variance bound imply its eta-squared bound; the variance bound is intended
to be discharged by the independent concentration theorem. The original
local scalar and entire rotating bracket are retained. No desired temporal
K0 bound, centroid equation, or integrability of Omega itself is an input.
-/

noncomputable section
namespace EulerLean.Patch.ActualAdaptedTimeCost

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open AdaptedRadius AdaptedTimeDerivative AdaptedDerivativeBounds MaterialStreamHessian
open AdaptedInteractionTimeBounds AdaptedTotalTimeBounds
open scoped ENNReal Topology

def centroidDefect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : SpaceTime → ℝ) (t : ℝ) (i : ι) : Plane :=
  centroidRate (μ i) u t - PointEnergyVelocity.pointVelocity ε (centers μ) P t i

def relativeVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (P : SpaceTime → ℝ)
    (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) : ι → Plane :=
  RigidEnergyCorrection.relativeVelocity (fun j => μ j t)
    (PointEnergyVelocity.pointVelocity ε (centers μ) P t) (c t) (a t) (Ω t)

def timeRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (θ Ω : ℝ → ℝ) (i : ι) (t : ℝ) (y : Plane) : ℝ :=
  clusterRate ε (centers μ) θ i t (relativeVelocity ε μ P c a Ω t) (centroidDefect ε μ u P t) y +
    correctionRate P (centers μ i t) (θ t) (ε i) (deriv Ω t) (Ω t) t (centroidRate (μ i) u t) y

def cost (η A B H W ω dω : ℝ) : ℝ := B + W + |dω| + |ω| * A + η ^ 2 * (1 + H + H ^ 2)

def boundConstant (m ell Cvar : ℝ) : ℝ :=
  let L := 4 * m / ell ^ 3
  let J := 256 * m / ell ^ 3
  1 + L + Cvar * (L * J + L + J + 1)

theorem centroid_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (Ω : ℝ → ℝ) (t : ℝ) (i : ι) :
    centroidRate (μ i) u t = a t + Ω t • perp (centers μ i t - c t) +
      relativeVelocity ε μ P c a Ω t i + centroidDefect ε μ u P t i := by
  unfold relativeVelocity RigidEnergyCorrection.relativeVelocity centroidDefect
  change _ = a t + Ω t • perp (centers μ i t - c t) +
    (PointEnergyVelocity.pointVelocity ε (centers μ) P t i - a t - Ω t • perp (centers μ i t - c t)) + _
  abel

/-- Elementary coefficient absorption retains precisely the source's
eta-squared (1+H+H^2), W, material, angular and Omega-prime terms. -/
theorem coefficient_le {L J Cvar η A B H W ω dω : ℝ}
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hC : 0 ≤ Cvar) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hW : 0 ≤ W) :
    L * (W + (J + H) * Cvar * η ^ 2) + B + ((J + H) * Cvar * η ^ 2) * H + |ω| * A + |dω| / 2 ≤
      (1 + L + Cvar * (L * J + L + J + 1)) * cost η A B H W ω dω := by
  let C := 1 + L + Cvar * (L * J + L + J + 1)
  have hprod : 0 ≤ Cvar * (L * J + L + J + 1) := by positivity
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith
  have hCL : L ≤ C := by dsimp only [C]; linarith
  have hCC : Cvar * (L * J + L + J + 1) ≤ C := by dsimp only [C]; linarith
  have hpoly : L * J + (L + J) * H + H ^ 2 ≤ (L * J + L + J + 1) * (1 + H + H ^ 2) := by
    have hp : 0 ≤ (L + J + 1) + (L * J + 1) * H + (L * J + L + J) * H ^ 2 := by positivity
    nlinarith
  have herr : L * ((J + H) * Cvar * η ^ 2) + ((J + H) * Cvar * η ^ 2) * H ≤
      C * (η ^ 2 * (1 + H + H ^ 2)) := by
    calc
      _ = Cvar * η ^ 2 * (L * J + (L + J) * H + H ^ 2) := by ring
      _ ≤ Cvar * η ^ 2 * ((L * J + L + J + 1) * (1 + H + H ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (Cvar * (L * J + L + J + 1)) * (η ^ 2 * (1 + H + H ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCC (by positivity)
  have hb := mul_le_mul_of_nonneg_right hC1 hB
  have hw := mul_le_mul_of_nonneg_right hCL hW
  have ho := mul_le_mul_of_nonneg_right hC1 (mul_nonneg (abs_nonneg ω) hA)
  have hd := mul_le_mul_of_nonneg_right hC1 (abs_nonneg dω)
  dsimp only [cost]
  change _ ≤ C * _
  nlinarith [abs_nonneg dω]

/-- Genuine canonical row and averaging identities bound the ACTUAL
centroid defect. Both internal and exterior errors remain actual integrals. -/
theorem centroidDefect_bound_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (P : SpaceTime → ℝ)
    (t : ℝ) (hε : ∀ j, |ε j| = 1)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x)
    (hmass : ∀ j, (∫ x : Plane, μ j t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r ell H : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 8)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ j t) r → μ j t x = 0)
    (hsep : ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hstream : ∀ j, perp (gradient (fun x : Plane => P (t, x)) (centers μ j t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ j t))
    (hV : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x)
    (hH : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖fderiv ℝ (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t)) x‖ ≤ H) (i : ι) :
    ‖centroidDefect ε μ u P t i‖ ≤ (256 * (Fintype.card ι : ℝ) / ell ^ 3) *
      (∑ j, CorrectedEnergyStatic.variance (μ j t)) + H * CorrectedEnergyStatic.variance (μ i t) := by
  let V := ClusterVarianceDynamics.exteriorField ε μ u
  have hfield (x : Plane) : u t x = canonicalVelocity (ClusterEnergy.vorticity ε (fun j => μ j t)) x + V t x := by
    dsimp only [V, ClusterVarianceDynamics.exteriorField, ClusterVarianceDynamics.clusterVorticity]
    abel
  have hsrc := CentroidDynamics.sourceRate_eq_centroidRate ε μ u V h1 hTop hmass hu hspeed hfield i
  have hpoint := ClusterSourceEnergyRate.pointVelocity_eq ε μ u P t hstream i
  have heq : centroidDefect ε μ u P t i = CentroidDynamics.internalError ε μ i t + CentroidDynamics.exteriorError (μ i) V t := by
    unfold centroidDefect
    rw [← hsrc.2.2.2, CentroidDynamics.sourceRate, ← hpoint]
    abel
  have hi := CentroidAveragingError.internal_centroid_error ε (fun j => μ j t) i hε h1 hTop hpos hmass
    hr hell hrl hs (hsep i)
  have hiEq : (∫ x : Plane, μ i t x • CentroidAveragingError.internalField ε (fun j => μ j t) i x) -
      CentroidAveragingError.pointField ε (fun j => μ j t) i = CentroidDynamics.internalError ε μ i t := by
    rw [hi.2.1]
    simp only [CentroidDynamics.internalError, ClusterImpulse.internalError, CentroidAveragingError.pointField,
      smul_sub, Finset.sum_sub_distrib]
  have he := CentroidAveragingError.exterior_centroid_error hr (hTop i) (hpos i) (hmass i)
    (hs i) (hV i) (hH i)
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (by rw [← hiEq]; exact hi.2.2.2) he.2)

theorem boundConstant_nonneg {m ell Cvar : ℝ} (hm : 0 ≤ m) (hell : 0 < ell) (hC : 0 ≤ Cvar) :
    0 ≤ boundConstant m ell Cvar := by
  dsimp only [boundConstant]
  positivity

/-- At a genuine physical derivative slice, actual centroid defects and
the variance conclusion give the source temporal coefficient. All point,
averaged and relative velocities are the literal physical definitions. -/
theorem time_bound_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (P : SpaceTime → ℝ)
    (c a : ℝ → Plane) (θ Ω : ℝ → ℝ) (t : ℝ)
    (hε : ∀ j, |ε j| = 1)
    (h1 : ∀ j, MemLp (μ j t) 1 volume) (hTop : ∀ j, MemLp (μ j t) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ j t x)
    (hmass : ∀ j, (∫ x : Plane, μ j t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) {U : ℝ} (hspeed : ∀ x, ‖u t x‖ ≤ U)
    {r ell η Cvar A B H : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hCvar : 0 ≤ Cvar) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hH0 : 0 ≤ H)
    (hs : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers μ j t) r → μ j t x = 0)
    (hsep : ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hvar : (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2)
    (hb : ∀ j, HasDerivAt (centers μ j) (centroidRate (μ j) u t) t)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω (deriv Ω t) t)
    (I : ι → Set ℝ) (hI : ∀ j, IsOpen (I j)) (htI : ∀ j, t ∈ I j)
    (hV : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      (I j ×ˢ Metric.ball (centers μ j t) (2 * r)))
    (hP : ∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ j s, s ∈ I j → ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
      perp (gradient (fun z : Plane => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x)
    (hA : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A)
    (hB : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t j) (t, x)‖ ≤ B)
    (hH : ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H)
    (i : ι) {y : Plane} (hy : ‖y‖ < r) :
    HasDerivAt (fun s => totalCorrection ε (centers μ) θ Ω P i s y) (timeRate ε μ u P c a θ Ω i t y) t ∧
      |timeRate ε μ u P c a θ Ω i t y| ≤ boundConstant (Fintype.card ι) ell Cvar *
        cost η A B H (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t) * ‖y‖ ^ 2 := by
  let V := Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)
  let m : ℝ := Fintype.card ι
  let L := 4 * m / ell ^ 3
  let J := 256 * m / ell ^ 3
  let D := (J + H) * Cvar * η ^ 2
  let W₀ : ℝ := RigidEnergyRateEstimate.defectBound ε μ P c a Ω t
  have hL : 0 ≤ L := by dsimp only [L, m]; positivity
  have hJ : 0 ≤ J := by dsimp only [J, m]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hW₀ : 0 ≤ W₀ := (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t).coe_nonneg
  have hI0 (j : ι) : 0 ≤ CorrectedEnergyStatic.variance (μ j t) := integral_nonneg_of_ae
    ((hpos j).mono fun x hx => mul_nonneg hx (sq_nonneg _))
  have hIi (j : ι) : CorrectedEnergyStatic.variance (μ j t) ≤ Cvar * η ^ 2 :=
    (Finset.single_le_sum (fun k _ => hI0 k) (Finset.mem_univ j)).trans hvar
  have hcenterStream (j : ι) : perp (gradient (fun x : Plane => P (t, x)) (centers μ j t)) =
      ClusterVarianceDynamics.exteriorField ε μ u t (centers μ j t) :=
    hstream j t (htI j) _ (Metric.mem_ball_self (by positivity))
  have hspatial (j : ι) (x : Plane) (hx : ‖x - centers μ j t‖ < 2 * r) :
      ContDiffAt ℝ 2 (ClusterVarianceDynamics.exteriorField ε μ u t) x := by
    have hsl : ContDiffOn ℝ (⊤ : ℕ∞) (ClusterVarianceDynamics.exteriorField ε μ u t)
        (Metric.ball (centers μ j t) (2 * r)) :=
      (hV j).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨htI j, hy⟩)
    exact (hsl.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_eq_norm] using hx))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hδ (j : ι) : ‖centroidDefect ε μ u P t j‖ ≤ D := by
    have hh := centroidDefect_bound_at ε μ u P t hε h1 hTop hpos hmass hu hspeed hr hell
      (by linarith) hs hsep hcenterStream hspatial hH j
    exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hvar hJ)
      (mul_le_mul_of_nonneg_left (hIi j) hH0)).trans_eq (by dsimp only [D]; ring))
  have hb' (j : ι) : HasDerivAt (centers μ j)
      (a t + Ω t • perp (centers μ j t - c t) + relativeVelocity ε μ P c a Ω t j + centroidDefect ε μ u P t j) t := by
    rw [← centroid_decomposition ε μ u P c a Ω t j]
    exact hb j
  have hE : ‖a t + Ω t • perp (centers μ i t - c t) + relativeVelocity ε μ P c a Ω t i + centroidDefect ε μ u P t i -
      PointEnergyVelocity.pointVelocity ε (centers μ) P t i‖ ≤ D := by
    rw [← centroid_decomposition ε μ u P c a Ω t i]
    exact hδ i
  have hh := ActualAdaptedTimeBounds.actual_total_time_bound
    (P := P) (V := V) (b := centers μ) (c := c t) (c' := a t)
    (v := PointEnergyVelocity.pointVelocity ε (centers μ) P t i)
    (hI i) i hell hr (by linarith) hW₀ hD hH0 hθ hΩ hb' hε (hsep i)
    (fun j => RigidEnergyRateEstimate.norm_relativeVelocity_le_defect ε μ P c a Ω t j) hδ
    (hV i) (hP i) (hstream i) (htI i) hE (hA i) (hB i) (hH i) hy
  rw [← centroid_decomposition ε μ u P c a Ω t i] at hh
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (coefficient_le hL hJ hCvar hA0 hB0 hH0 hW₀) (sq_nonneg ‖y‖)

/-- The SAME original physical RLF supplies the actual centroid jets on
ONE common conull time set before every component and spatial point.
Omega is only AC; its actual derivative is used. The variance bound is
the separate concentration premise, not a temporal-cost conclusion. -/
theorem time_bound_ae {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀ j, MemLp (μ₀ j) 1 volume) (hTop : ∀ j, MemLp (μ₀ j) ⊤ volume)
    (hpos : ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ j x)
    (hmass : ∀ j, (∫ x : Plane, μ₀ j x) = 1) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (P : SpaceTime → ℝ) (c a : ℝ → Plane) (θ Ω : ℝ → ℝ)
    (hθ : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt θ (Ω t) t)
    (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (hε : ∀ j, |ε j| = 1) {r ell η Cvar : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hCvar : 0 ≤ Cvar)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers μ j t) r → μ j t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (hvar : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, CorrectedEnergyStatic.variance (μ j t)) ≤ Cvar * η ^ 2)
    (A B H : ℝ → ℝ)
    (hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (J : ℝ → ι → Set ℝ) (hJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsOpen (J t j))
    (htJ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, t ∈ J t j)
    (hV : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (J t j ×ˢ Metric.ball (centers μ j t) (2 * r)))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
      ∀ x ∈ Metric.ball (centers μ j t) (2 * r), ContDiffAt ℝ 3 P (s, x))
    (hstream : ∀ t ∈ Icc (0 : ℝ) T, ∀ j s, s ∈ J t j →
      ∀ x ∈ Metric.ball (centers μ j t) (2 * r),
        perp (gradient (fun z : Plane => P (s, z)) x) = ClusterVarianceDynamics.exteriorField ε μ u s x)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ A t)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖materialJacobian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
        (PointEnergyVelocity.pointVelocity ε (centers μ) P t j) (t, x)‖ ≤ B t)
    (hH : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, ‖x - centers μ j t‖ < 2 * r →
      ‖spatialHessian (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u)) (t, x)‖ ≤ H t) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i, ∀ y : Plane, ‖y‖ < r →
      HasDerivAt (fun s => totalCorrection ε (centers μ) θ Ω P i s y) (timeRate ε μ u P c a θ Ω i t y) t ∧
        |timeRate ε μ u P c a θ Ω i t y| ≤ boundConstant (Fintype.card ι) ell Cvar *
          cost η (A t) (B t) (H t) (RigidEnergyRateEstimate.defectBound ε μ P c a Ω t) (Ω t) (deriv Ω t) * ‖y‖ ^ 2 := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : ι) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport j)
      (h1 j) (hTop j) (hpos j) (hmass j) ht
  have hcent (j : ι) := IntervalCentroidTransport.centroid_transport hT hflow (htransport j)
    (memLp_one_iff_integrable.mp (h1 j)) (hc j) (hμ j) hu hU hspeed
  have hΩHD : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt Ω (deriv Ω t) t := by
    filter_upwards [hΩ.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  filter_upwards [ae_all_iff.mpr (fun j => (hcent j).2.2.1), hΩHD, hθ,
    hu.prodMk_left.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t hbt hΩt hθt hut htm
  have ht := Ioo_subset_Icc_self htm
  intro i y hy
  exact time_bound_at ε μ u P c a θ Ω t hε (fun j => (hp t ht j).1) (fun j => (hp t ht j).2.1)
    (fun j => (hp t ht j).2.2.1) (fun j => (hp t ht j).2.2.2) hut (hspeed t ht) hr hell hrl
    hCvar (hA0 t ht) (hB0 t ht) (hH0 t ht) (hs t ht) (hsep t ht) (hvar t ht) hbt hθt hΩt
    (J t) (hJ t ht) (htJ t ht) (hV t ht) (hP t ht) (hstream t ht) (hA t ht) (hB t ht) (hH t ht) i hy

end EulerLean.Patch.ActualAdaptedTimeCost
