import EulerLean.Vortex.OutgoingAsymptotics
import EulerLean.Vortex.ConfigurationField
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# One fixed physical rotation normalizes the actual outgoing direction

Source: Proposition 2.4, PDF pp.17–18. Rotations preserve the actual kernel,
the full labeled four-vortex field, and the isolated central field. The
normalizing rotation is chosen once from the actual integral-defined unit
outgoing direction. No time-dependent or per-scale phase choice occurs.
-/

noncomputable section

namespace EulerLean.Vortex.RotationNormalization

open Set MeasureTheory Intrinsic

def rotateState (q : Circle) (x : VortexState) : VortexState :=
  (rotation q x.1, rotation q x.2)

def rotateOrbit (q : Circle) (u : ℝ → VortexState) : ℝ → VortexState :=
  fun t => rotateState q (u t)

def rotateConfiguration (q : Circle) (y : ConfigurationField.Configuration) :
    ConfigurationField.Configuration := fun i => rotation q (y i)

/-- The source's oriented perpendicular commutes with every physical rotation. -/
theorem perp_rotation (q : Circle) (z : Plane) :
    perp (rotation q z) = rotation q (perp z) := by
  simp only [perp, rotation_apply]
  ring

theorem normSq_rotation (q : Circle) (z : Plane) :
    Complex.normSq (rotation q z) = Complex.normSq z := by
  simp only [Complex.normSq_eq_norm_sq, LinearIsometryEquiv.norm_map]

/-- Covariance holds even at the zero extension of the singular kernel. -/
theorem kernel_rotation (q : Circle) (z : Plane) :
    kernel (rotation q z) = rotation q (kernel z) := by
  rw [kernel, normSq_rotation, perp_rotation, kernel]
  exact (LinearIsometryEquiv.map_smul (e := rotation q) _ _).symm

theorem positiveVelocity_rotation (q : Circle) (z w : Plane) :
    positiveVelocity (rotation q z) (rotation q w) = rotation q (positiveVelocity z w) := by
  have htwo : 2 * rotation q z = rotation q (2 * z) := by
    simp only [rotation_apply]
    ring
  rw [positiveVelocity, htwo, ← map_sub (rotation q) z w,
    ← map_add (rotation q) z w, kernel_rotation, kernel_rotation, kernel_rotation,
    positiveVelocity, map_sub, map_sub]

theorem negativeVelocity_rotation (q : Circle) (z w : Plane) :
    negativeVelocity (rotation q z) (rotation q w) = rotation q (negativeVelocity z w) := by
  have htwo : 2 * rotation q w = rotation q (2 * w) := by
    simp only [rotation_apply]
    ring
  rw [negativeVelocity, htwo, ← map_sub (rotation q) w z,
    ← map_add (rotation q) w z, kernel_rotation, kernel_rotation, kernel_rotation,
    negativeVelocity, map_add, map_add, map_neg]

theorem isolatedField_rotation (q : Circle) (x : VortexState) :
    isolatedField (rotateState q x) = rotateState q (isolatedField x) := by
  exact Prod.ext (positiveVelocity_rotation q x.1 x.2) (negativeVelocity_rotation q x.1 x.2)

/-- The full four-vortex sum has the same rotation covariance and labels. -/
theorem field_rotation (q : Circle) (y : ConfigurationField.Configuration) :
    ConfigurationField.field (rotateConfiguration q y) =
      rotateConfiguration q (ConfigurationField.field y) := by
  classical
  ext i
  simp only [ConfigurationField.field, rotateConfiguration, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · simp only [if_pos hji, map_zero]
  · simp only [if_neg hji, ← map_sub (rotation q) (y i) (y j), kernel_rotation]
    exact (LinearIsometryEquiv.map_smul (e := rotation q) _ _).symm

theorem collisionFree_rotation (q : Circle) {x : VortexState} (hx : x ∈ collisionFree) :
    rotateState q x ∈ collisionFree := by
  change rotation q x.1 ≠ 0 ∧ rotation q x.2 ≠ 0 ∧
    rotation q x.1 - rotation q x.2 ≠ 0 ∧ rotation q x.1 + rotation q x.2 ≠ 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact hx.1 ((rotation q).injective (by simpa only [map_zero] using h))
  · intro h
    exact hx.2.1 ((rotation q).injective (by simpa only [map_zero] using h))
  · intro h
    exact hx.2.2.1 ((rotation q).injective (by simpa only [map_sub, map_zero] using h))
  · intro h
    exact hx.2.2.2 ((rotation q).injective (by simpa only [map_add, map_zero] using h))

theorem configuration_collisionFree_rotation (q : Circle)
    {y : ConfigurationField.Configuration} (hy : y ∈ ConfigurationField.collisionFree) :
    rotateConfiguration q y ∈ ConfigurationField.collisionFree := by
  intro i j hij h
  exact hy i j hij ((rotation q).injective h)

theorem cross_rotation (q : Circle) (z w : Plane) :
    rotation q z * star (rotation q w) = z * star w := by
  have hunit : (q : ℂ) * star (q : ℂ) = 1 := by
    simp only [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  calc
    _ = ((q : ℂ) * star (q : ℂ)) * (z * star w) := by
      simp only [rotation_apply, star_mul]
      ring
    _ = _ := by rw [hunit, one_mul]

@[simp] theorem A_rotation (q : Circle) (z w : Plane) :
    A (rotation q z) (rotation q w) = A z w := by
  simp only [A, normSq_rotation]

@[simp] theorem R_rotation (q : Circle) (z w : Plane) :
    R (rotation q z) (rotation q w) = R z w := by
  simp only [R, LinearIsometryEquiv.norm_map]

@[simp] theorem B_rotation (q : Circle) (z w : Plane) :
    B (rotation q z) (rotation q w) = B z w := by
  simp only [B, cross_rotation]

@[simp] theorem C_rotation (q : Circle) (z w : Plane) :
    C (rotation q z) (rotation q w) = C z w := by
  simp only [C, cross_rotation]

@[simp] theorem U_rotation (q : Circle) (z w : Plane) :
    ActualSaddle.U (rotation q z) (rotation q w) = ActualSaddle.U z w := by
  simp only [ActualSaddle.U, ActualSaddle.X, ActualSaddle.Y, A_rotation, R_rotation, B_rotation]

@[simp] theorem V_rotation (q : Circle) (z w : Plane) :
    ActualSaddle.V (rotation q z) (rotation q w) = ActualSaddle.V z w := by
  simp only [ActualSaddle.V, ActualSaddle.X, ActualSaddle.Y, A_rotation, R_rotation, B_rotation]

/-- Rotating a genuine isolated trajectory gives a genuine trajectory of the
same field, rather than a postulated transformed evolution. -/
theorem hasDerivAt_rotateOrbit (q : Circle) {u : ℝ → VortexState} {t : ℝ}
    (hu : HasDerivAt u (isolatedField (u t)) t) :
    HasDerivAt (rotateOrbit q u) (isolatedField (rotateOrbit q u t)) t := by
  have hz : HasDerivAt (fun s => (u s).1) (positiveVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hu.hasFDerivAt.fst.hasDerivAt
  have hw : HasDerivAt (fun s => (u s).2) (negativeVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hu.hasFDerivAt.snd.hasDerivAt
  have hz' := (rotation q : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt t hz
  have hw' := (rotation q : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt t hw
  change HasDerivAt (fun s => (rotation q (u s).1, rotation q (u s).2))
    (positiveVelocity (rotation q (u t).1) (rotation q (u t).2),
      negativeVelocity (rotation q (u t).1) (rotation q (u t).2)) t
  rw [positiveVelocity_rotation, negativeVelocity_rotation]
  exact hz'.prodMk hw'

theorem hasDerivAt_rotateConfiguration (q : Circle)
    {y : ℝ → ConfigurationField.Configuration} {t : ℝ}
    (hy : HasDerivAt y (ConfigurationField.field (y t)) t) :
    HasDerivAt (fun s => rotateConfiguration q (y s))
      (ConfigurationField.field (rotateConfiguration q (y t))) t := by
  rw [field_rotation]
  apply hasDerivAt_pi.mpr
  intro i
  exact (rotation q : Plane →L[ℝ] Plane).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mp hy i)

theorem vector_rotation (q : Circle) (u : ℝ → VortexState) (t : ℝ) :
    OutgoingAsymptotics.vector (rotateOrbit q u) t = rotation q (OutgoingAsymptotics.vector u t) := by
  simp only [OutgoingAsymptotics.vector, Outgoing.pairVector, rotateOrbit, rotateState, map_sub]

theorem vectorVelocity_rotation (q : Circle) (u : ℝ → VortexState) (t : ℝ) :
    OutgoingAsymptotics.vectorVelocity (rotateOrbit q u) t =
      rotation q (OutgoingAsymptotics.vectorVelocity u t) := by
  simp only [OutgoingAsymptotics.vectorVelocity, rotateOrbit, rotateState,
    positiveVelocity_rotation, negativeVelocity_rotation, map_sub]

/-- Absolute convergence of the actual first integral is preserved. -/
theorem integrable_vectorVelocity_rotation (q : Circle) (u : ℝ → VortexState)
    (hint : IntegrableOn (OutgoingAsymptotics.vectorVelocity u) (Ioi 0)) :
    IntegrableOn (OutgoingAsymptotics.vectorVelocity (rotateOrbit q u)) (Ioi 0) := by
  change Integrable (fun t => OutgoingAsymptotics.vectorVelocity (rotateOrbit q u) t) _
  simp_rw [vectorVelocity_rotation]
  simpa only [LinearIsometryEquiv.coe_coe''] using
    (rotation q : Plane →L[ℝ] Plane).integrable_comp hint

/-- Pass the actual bounded real linear rotation through the genuinely
integrable derivative integral defining the first asymptotic vector. -/
theorem vectorLimit_rotation (q : Circle) (u : ℝ → VortexState)
    (hint : IntegrableOn (OutgoingAsymptotics.vectorVelocity u) (Ioi 0)) :
    OutgoingAsymptotics.vectorLimit (rotateOrbit q u) =
      rotation q (OutgoingAsymptotics.vectorLimit u) := by
  have hcomm : (∫ t in Ioi (0 : ℝ), rotation q (OutgoingAsymptotics.vectorVelocity u t)) =
      rotation q (∫ t in Ioi (0 : ℝ), OutgoingAsymptotics.vectorVelocity u t) := by
    simpa only [LinearIsometryEquiv.coe_coe''] using
      (rotation q : Plane →L[ℝ] Plane).integral_comp_comm hint
  simp only [OutgoingAsymptotics.vectorLimit, vector_rotation, vectorVelocity_rotation]
  rw [hcomm, map_add]

theorem outDirection_rotation (q : Circle) (u : ℝ → VortexState)
    (hint : IntegrableOn (OutgoingAsymptotics.vectorVelocity u) (Ioi 0)) :
    OutgoingAsymptotics.outDirection (rotateOrbit q u) =
      rotation q (OutgoingAsymptotics.outDirection u) := by
  rw [OutgoingAsymptotics.outDirection, vectorLimit_rotation q u hint, kernel_rotation,
    OutgoingAsymptotics.outDirection, map_neg]

/-- One fixed circle element sending a given unit direction to the real axis. -/
def normalizingCircle (e : Plane) (he : ‖e‖ = 1) : Circle :=
  (⟨e, mem_sphere_zero_iff_norm.mpr he⟩ : Circle)⁻¹

theorem normalizingCircle_apply (e : Plane) (he : ‖e‖ = 1) :
    rotation (normalizingCircle e he) e = 1 := by
  change e⁻¹ * e = 1
  exact inv_mul_cancel₀ (norm_pos_iff.mp (by rw [he]; norm_num))

/-- The actual outgoing orbit can be normalized by a single fixed physical
rotation. Its ODE, noncollision, and initial source branch/section survive;
the actual integral-defined outgoing direction becomes exactly e₁=1. -/
theorem actual_normalized_outgoing {u : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 16 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    ∃ q : Circle,
      OutgoingAsymptotics.outDirection (rotateOrbit q u) = 1 ∧
      (∀ t ∈ Ioi a, rotateOrbit q u t ∈ collisionFree ∧
        HasDerivAt (rotateOrbit q u) (isolatedField (rotateOrbit q u t)) t) ∧
      IntegrableOn (OutgoingAsymptotics.vectorVelocity (rotateOrbit q u)) (Ioi 0) ∧
      A (rotateOrbit q u 0).1 (rotateOrbit q u 0).2 = 1 ∧
      ActualSaddle.V (rotateOrbit q u 0).1 (rotateOrbit q u 0).2 = 0 ∧
      0 < ActualSaddle.U (rotateOrbit q u 0).1 (rotateOrbit q u 0).2 ∧
      0 < C (rotateOrbit q u 0).1 (rotateOrbit q u 0).2 ∧
      R (rotateOrbit q u 0).1 (rotateOrbit q u 0).2 = 8 * K ^ 2 := by
  obtain ⟨hint, _, _, he, _, _⟩ :=
    OutgoingAsymptotics.vector_asymptotics ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  let q := normalizingCircle (OutgoingAsymptotics.outDirection u) he
  refine ⟨q, ?_, ?_, integrable_vectorVelocity_rotation q u hint, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outDirection_rotation q u hint]
    exact normalizingCircle_apply _ he
  · intro t ht
    exact ⟨collisionFree_rotation q (hfree t ht), hasDerivAt_rotateOrbit q (hu t ht)⟩
  · simpa only [rotateOrbit, rotateState, A_rotation] using hA₀
  · simpa only [rotateOrbit, rotateState, V_rotation] using hV₀
  · simpa only [rotateOrbit, rotateState, U_rotation] using hU₀
  · simpa only [rotateOrbit, rotateState, C_rotation] using hC₀
  · simpa only [rotateOrbit, rotateState, R_rotation] using hR₀

end EulerLean.Vortex.RotationNormalization
