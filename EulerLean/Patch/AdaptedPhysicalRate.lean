import EulerLean.Patch.AdaptedRateDecomposition
import EulerLean.Patch.IntervalClusterRemainder

/-!
# Actual moving-frame self, frozen and remainder velocities

Source: PDF pp.78--79. The exterior is the literal physical velocity
minus the canonical total vorticity field. A local scalar stream is
identified with that exterior only at the center and receiving point.
The frozen field is then the actual tangent field of the unchanged
adapted power. Kernel covariance includes the origin and the canonical
singular integrals are justified by genuine L1/intersection L-infinity.
These are pointwise rate identities, not a moment-growth estimate.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedPhysicalRate

open Set Filter MeasureTheory Euler TransportMoment AdaptedRadius AdaptedParameterScalar
  AdaptedRateDecomposition PointwiseClusterReplacement IntervalClusterRemainder
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal physical frozen field is the unchanged source frozen
stream field after the actual inverse rotation. Only the two genuine
exterior stream values are needed for this algebraic identity. -/
theorem frozenField_eq_rotated_flat (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (i : ι) (t θ Ω : ℝ) {Ψ : Plane → ℝ} {y : Plane}
    (hb : ∀ j, j ≠ i → centroid (μ i) t ≠ centroid (μ j) t)
    (hx : ∀ j, j ≠ i →
      CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y ≠ centroid (μ j) t)
    (hΨb : DifferentiableAt ℝ Ψ (centroid (μ i) t))
    (hΨx : DifferentiableAt ℝ Ψ (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y))
    (hstreamb : perp (gradient Ψ (centroid (μ i) t)) = exteriorVelocity ε μ u t (centroid (μ i) t))
    (hstreamx : perp (gradient Ψ (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y)) =
      exteriorVelocity ε μ u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y)) :
    (rotation (Circle.exp θ)).symm
        (flatFrozenField ε μ u i t (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y)) -
      Ω • perp y =
    frozenField (regularPointStream ε (fun j => centroid (μ j) t) i Ψ)
      (centroid (μ i) t) θ (ε i) Ω y := by
  rw [← actualFrozenField_eq_frozenField ε (fun j => centroid (μ j) t) i hb hx hΨb hΨx]
  have hpx : regularPointVelocity ε (fun j => centroid (μ j) t) i Ψ
      (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y) =
      pointRegularField ε (fun j => μ j t) i
        (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y) +
        exteriorVelocity ε μ u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y) := by
    rw [regularPointVelocity, hstreamx]
    rfl
  have hpb : regularPointVelocity ε (fun j => centroid (μ j) t) i Ψ (centroid (μ i) t) =
      CentroidAveragingError.pointField ε (fun j => μ j t) i +
        exteriorVelocity ε μ u t (centroid (μ i) t) := by
    rw [regularPointVelocity, hstreamb]
    rfl
  simp only [CenteredRotatingDensity.coordinates_apply] at hpx
  simp only [actualFrozenField, hpx, hpb, flatFrozenField,
    CenteredRotatingDensity.coordinates_apply, add_sub_cancel_left,
    Vortex.RotationNormalization.kernel_rotation, map_add, map_smul,
    LinearIsometryEquiv.symm_apply_apply, map_sub]
  abel

/-- The genuine centered physical velocity splits into the frozen
tangent field, the rotated canonical self correction, and the literal
rotated physical remainder. The centroid derivative is unchanged. -/
theorem rotated_velocity_decomposition (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (i : ι) (t θ Ω : ℝ) {Ψ : Plane → ℝ} {y : Plane}
    (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hb : ∀ j, j ≠ i → centroid (μ i) t ≠ centroid (μ j) t)
    (hx : ∀ j, j ≠ i →
      CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y ≠ centroid (μ j) t)
    (hΨb : DifferentiableAt ℝ Ψ (centroid (μ i) t))
    (hΨx : DifferentiableAt ℝ Ψ (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y))
    (hstreamb : perp (gradient Ψ (centroid (μ i) t)) = exteriorVelocity ε μ u t (centroid (μ i) t))
    (hstreamx : perp (gradient Ψ (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y)) =
      exteriorVelocity ε μ u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y)) :
    (rotation (Circle.exp θ)).symm
        (u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y) - deriv (centroid (μ i)) t) -
        Ω • perp y =
      frozenField (regularPointStream ε (fun j => centroid (μ j) t) i Ψ)
        (centroid (μ i) t) θ (ε i) Ω y +
      ε i • (canonicalVelocity (CenteredRotatingDensity.density (μ i t) (centroid (μ i) t) θ) y - kernel y) +
      rotatedRemainder ε μ u i t θ y := by
  let x := CenteredRotatingDensity.coordinates (centroid (μ i) t) θ y
  have he : u t x - deriv (centroid (μ i)) t =
      flatFrozenField ε μ u i t x +
      ε i • (canonicalVelocity (μ i t) x - kernel (x - centroid (μ i) t)) +
      centeredRemainder ε μ u i t x := by
    unfold centeredRemainder
    abel
  rw [he, map_add, map_add,
    CanonicalRotatingDensity.selfCorrection_density h1 hTop (centroid (μ i) t) θ (ε i) y,
    ← frozenField_eq_rotated_flat ε μ u i t θ Ω hb hx hΨb hΨx hstreamb hstreamx]
  dsimp only [x, rotatedRemainder]
  abel

/-- The exact actual material density is self plus temporal plus regular
remainder. The frozen contribution vanishes by the proved Hamiltonian
tangency. Every time rate is a genuine derivative of the unchanged
parameter/physical function; only first center, theta and Omega jets occur. -/
theorem material_rate_decomposition (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (i : ι) {Ψ : ℝ × Plane → ℝ} {θ Ω : ℝ → ℝ} {t : ℝ} {y : Plane}
    (hbJet : ∀ j, HasDerivAt (centroid (μ j)) (deriv (centroid (μ j)) t) t)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω (deriv Ω t) t)
    (hε : ε i ≠ 0) (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hb : ∀ j, j ≠ i → centroid (μ i) t ≠ centroid (μ j) t)
    (hx : ∀ j, j ≠ i →
      CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y ≠ centroid (μ j) t)
    (hΨb : ContDiffAt ℝ 3 Ψ (t, centroid (μ i) t))
    (hΨx : ContDiffAt ℝ 3 Ψ
      (t, CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y))
    (hstreamb : perp (gradient (fun x => Ψ (t, x)) (centroid (μ i) t)) =
      exteriorVelocity ε μ u t (centroid (μ i) t))
    (hstreamx : perp (gradient (fun x => Ψ (t, x))
        (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y)) =
      exteriorVelocity ε μ u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y)) :
    let b := fun j => centroid (μ j)
    let a := parameterPath b θ Ω
    let F := fun z => parameterPower ε i Ψ (a t, z)
    fderiv ℝ (scalar ε i Ψ)
        (a t, CenteredRotatingDensity.coordinates (b i t) (θ t) y)
        (deriv a t, u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y)) =
      fderiv ℝ F y
          (ε i • (canonicalVelocity (CenteredRotatingDensity.density (μ i t) (b i t) (θ t)) y - kernel y)) +
      24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t +
      fderiv ℝ F y (rotatedRemainder ε μ u i t (θ t) y) := by
  let b := fun j => centroid (μ j)
  let a := parameterPath b θ Ω
  let F := fun z => parameterPower ε i Ψ (a t, z)
  have ha : HasDerivAt a (1, fun j => deriv (centroid (μ j)) t, Ω t, deriv Ω t) t :=
    hasDerivAt_parameterPath hbJet hθ hΩ
  have hchain := material_chain_source_angle ε i (a := a) ha rfl hx hb hΨx hΨb
    (u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y))
  change fderiv ℝ (scalar ε i Ψ)
    (a t, CenteredRotatingDensity.coordinates (b i t) (θ t) y)
    ((1, fun j => deriv (centroid (μ j)) t, Ω t, deriv Ω t),
      u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y)) = _ at hchain
  have hΨbSlice : DifferentiableAt ℝ (fun x => Ψ (t, x)) (b i t) :=
    (hΨb.comp (b i t) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hΨxSlice : DifferentiableAt ℝ (fun x => Ψ (t, x))
      (CenteredRotatingDensity.coordinates (b i t) (θ t) y) :=
    (hΨx.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hsplit := rotated_velocity_decomposition ε μ u i t (θ t) (Ω t)
    h1 hTop hb hx hΨbSlice hΨxSlice hstreamb hstreamx
  have hreg : ContDiffAt ℝ 3 (regularStream ε i Ψ (a t))
      (CenteredRotatingDensity.coordinates (b i t) (θ t) y) := by
    exact (contDiffAt_regularStream ε i
      (p := (a t, CenteredRotatingDensity.coordinates (b i t) (θ t) y)) hx hΨx).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have htangent : fderiv ℝ F y
      (frozenField (regularPointStream ε (fun j => b j t) i (fun x => Ψ (t, x)))
        (b i t) (θ t) (ε i) (Ω t) y) = 0 :=
    adaptedPower_tangent hε (hreg.differentiableAt (by norm_num)) 12
  change fderiv ℝ (scalar ε i Ψ)
    (a t, CenteredRotatingDensity.coordinates (b i t) (θ t) y)
    (deriv a t, u t (CenteredRotatingDensity.coordinates (b i t) (θ t) y)) = _
  rw [ha.deriv, hchain]
  change 24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t +
    fderiv ℝ F y ((rotation (Circle.exp (θ t))).symm
      (u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y) -
        deriv (centroid (μ i)) t) - Ω t • perp y) = _
  rw [hsplit, map_add, map_add, htangent, zero_add]
  change 24 * F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t +
    (fderiv ℝ F y (ε i • (canonicalVelocity
      (CenteredRotatingDensity.density (μ i t) (b i t) (θ t)) y - kernel y)) +
    fderiv ℝ F y (rotatedRemainder ε μ u i t (θ t) y)) = _
  ring

end EulerLean.Patch.AdaptedPhysicalRate
