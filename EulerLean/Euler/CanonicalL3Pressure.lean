import EulerLean.Euler.RieszLpBounds
import EulerLean.Euler.CanonicalL2Pressure

/-!
# Actual L3 pressure from an L4 intersection L6 plane velocity

The pressure is the existing physical `CanonicalL2Pressure.pressure`,
not a new pressure representative. Its actual Euclidean-coordinate
product L2 classes agree with the source classes of the proved REAL
Riesz maps. Finite a.e. sums therefore identify the physical pressure
with the sum of the four actual real double-Riesz outputs.

Actual L4 and L6 membership prove each coordinate product belongs to
L2 intersection L3. The already proved scalar q=3 Riesz estimate then
gives genuine pressure L3 membership and a universal multiple of the
SQUARE of the true velocity L6 norm. All extended norms are finite
before their real values are compared. The pressure is SUM R_i R_j of
the products, with the source sign and NO additional 2*pi factor.

For canonical velocities, the actual L4 and L6 bounds are discharged
from real L1 intersection Lq vorticity, q>2, a common essential support
ball, and a common genuine norm bound. The pressure constant depends
only on q, M and R; no vorticity L-infinity bound is used.

An L2 weak-Poisson representative also inherits the bound by actual
whole-plane weak-harmonic L2 uniqueness. This permits transfer to a
previously constructed joint pressure without choosing a new one.
No global L2 velocity, velocity smoothness or momentum equation is
assumed or concluded by this spatial analytic module.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalL3Pressure
open Set Filter MeasureTheory RieszGradientL2 PlaneMeasure
open scoped ENNReal Topology

def component (u : Plane → Plane) (i : Fin 2) (x : Plane) : ℝ := coordinateDual i (u x)
def product (u : Plane → Plane) (i j : Fin 2) (x : Plane) : ℝ := component u i x * component u j x

theorem memLp_product_two {u : Plane → Plane} (hu : MemLp u 4 volume) (i j : Fin 2) :
    MemLp (product u i j) 2 volume :=
  CanonicalFarIntegrability.memLp_two_linear_product_of_memLp_four hu (coordinateDual i) (coordinateDual j)

theorem memLp_product_three {u : Plane → Plane} (hu : MemLp u 6 volume) (i j : Fin 2) :
    MemLp (product u i j) 3 volume := by
  have : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  exact (hu.continuousLinearMap_comp (coordinateDual j)).mul'
    (hu.continuousLinearMap_comp (coordinateDual i))

theorem norm_component_le (u : Plane → Plane) (i : Fin 2) (x : Plane) :
    ‖component u i x‖ ≤ ‖u x‖ := by
  fin_cases i
  · simpa [component, coordinateDual, Real.norm_eq_abs] using Complex.abs_re_le_norm (u x)
  · simpa [component, coordinateDual, Real.norm_eq_abs] using Complex.abs_im_le_norm (u x)

theorem norm_product_le {u : Plane → Plane} (i j : Fin 2) (x : Plane) :
    ‖product u i j x‖ ≤ ‖u x‖ ^ 2 := by
  rw [product, norm_mul, pow_two]
  exact mul_le_mul (norm_component_le u i x) (norm_component_le u j x) (norm_nonneg _) (norm_nonneg _)

theorem memLp_norm_square_three {u : Plane → Plane} (hu : MemLp u 6 volume) :
    MemLp (fun x => ‖u x‖ ^ 2) 3 volume := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat,
    show (6 : ℝ≥0∞) / 2 = 3 from
      ((ENNReal.eq_div_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr (by norm_num)).symm]
    using hu.norm_rpow_div (2 : ℝ≥0∞)

theorem eLpNorm_norm_square_three (u : Plane → Plane) :
    (eLpNorm (fun x => ‖u x‖ ^ 2) 3 volume).toReal = (eLpNorm u 6 volume).toReal ^ 2 := by
  have h := eLpNorm_norm_rpow (μ := (volume : Measure Plane)) (p := (3 : ℝ≥0∞)) u
    (by norm_num : (0 : ℝ) < 2)
  have he : eLpNorm (fun x => ‖u x‖ ^ 2) 3 volume = eLpNorm u 6 volume ^ 2 := by
    simpa only [Real.rpow_ofNat, ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat,
      show (3 : ℝ≥0∞) * 2 = 6 by norm_num] using h
  rw [he, ENNReal.toReal_pow]

theorem norm_product_three_le {u : Plane → Plane} (hu : MemLp u 6 volume) (i j : Fin 2) :
    (eLpNorm (product u i j) 3 volume).toReal ≤ (eLpNorm u 6 volume).toReal ^ 2 := by
  have he : eLpNorm (product u i j) 3 volume ≤ eLpNorm (fun x => ‖u x‖ ^ 2) 3 volume := by
    apply eLpNorm_mono_ae_real
    exact Eventually.of_forall (norm_product_le i j)
  exact (ENNReal.toReal_mono (memLp_norm_square_three hu).eLpNorm_ne_top he).trans_eq
    (eLpNorm_norm_square_three u)

theorem sourceClass_product {u : Plane → Plane} (hu : MemLp u 4 volume) (i j : Fin 2) :
    sourceClass ((memLp_product_two hu i j).toLp (product u i j)) =
      L2PressurePoisson.productL2 (CanonicalL2Pressure.memLp_coordinateVelocity hu) i j := by
  apply Lp.ext
  have hF := euclideanCoordinates_symm_measurePreserving.quasiMeasurePreserving.ae
    (memLp_product_two hu i j).coeFn_toLp
  filter_upwards [sourceClass_euclidean_ae ((memLp_product_two hu i j).toLp (product u i j)),
    L2PressurePoisson.coeFn_productL2 (CanonicalL2Pressure.memLp_coordinateVelocity hu) i j, hF]
    with y hsource hprod hF
  rw [hsource, hprod, hF]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [product, component, coordinateDual, CanonicalL2Pressure.coordinateVelocity]

theorem pressure_ae_sum {u : Plane → Plane} (hu : MemLp u 4 volume) :
    CanonicalL2Pressure.pressure hu =ᵐ[volume]
      fun x => ∑ i : Fin 2, ∑ j : Fin 2,
        riesz i j ((memLp_product_two hu i j).toLp (product u i j)) x := by
  have hp := euclideanCoordinates_measurePreserving.quasiMeasurePreserving.ae
    (L2PressurePoisson.pressure_ae_sum (CanonicalL2Pressure.memLp_coordinateVelocity hu))
  have hr (i j : Fin 2) := coeFn_riesz i j ((memLp_product_two hu i j).toLp (product u i j))
  filter_upwards [hp, ae_all_iff.mpr fun i : Fin 2 =>
    ae_all_iff.mpr fun j : Fin 2 => hr i j] with x hpx hrx
  change L2PressurePoisson.pressure _ (euclideanCoordinates x) = _
  rw [hpx]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hrx i j, sourceClass_product hu i j]

def scalarPressureConstant : ℝ := WeakOneL2StrongLp.nearOneConstant / Real.pi

theorem scalarPressureConstant_pos : 0 < scalarPressureConstant := by
  unfold scalarPressureConstant WeakOneL2StrongLp.nearOneConstant
  have h := CalderonZygmundWeakOne.weakConstant_pos
  positivity

def pressureConstant : ℝ := 4 * scalarPressureConstant

theorem pressureConstant_pos : 0 < pressureConstant :=
  mul_pos (by norm_num) scalarPressureConstant_pos

theorem product_riesz_three {u : Plane → Plane} (hu4 : MemLp u 4 volume)
    (hu6 : MemLp u 6 volume) (i j : Fin 2) :
    MemLp (riesz i j ((memLp_product_two hu4 i j).toLp (product u i j)) : Plane → ℝ) 3 volume ∧
      (eLpNorm (riesz i j ((memLp_product_two hu4 i j).toLp (product u i j)) : Plane → ℝ) 3 volume).toReal ≤
        scalarPressureConstant * (eLpNorm u 6 volume).toReal ^ 2 := by
  have hprod3 := memLp_product_three hu6 i j
  have hh := RieszLpBounds.riesz_linear_bound (by norm_num : (3 : ℝ) ≤ 3) i j
    (memLp_product_two hu4 i j) (by simpa only [ENNReal.ofReal_ofNat] using hprod3)
  have hcoef : WeakOneL2StrongLp.nearOneConstant * ((3 : ℝ) - 1) / (2 * Real.pi) =
      scalarPressureConstant := by
    unfold scalarPressureConstant
    field_simp
    ring
  simp only [ENNReal.ofReal_ofNat, hcoef] at hh
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (norm_product_three_le hu6 i j) scalarPressureConstant_pos.le

theorem memLp_and_norm_pressure_three {u : Plane → Plane} (hu4 : MemLp u 4 volume)
    (hu6 : MemLp u 6 volume) :
    MemLp (CanonicalL2Pressure.pressure hu4) 3 volume ∧
      (eLpNorm (CanonicalL2Pressure.pressure hu4) 3 volume).toReal ≤
        pressureConstant * (eLpNorm u 6 volume).toReal ^ 2 := by
  let a : Plane → ℝ := riesz 0 0 ((memLp_product_two hu4 0 0).toLp (product u 0 0))
  let b : Plane → ℝ := riesz 0 1 ((memLp_product_two hu4 0 1).toLp (product u 0 1))
  let c : Plane → ℝ := riesz 1 0 ((memLp_product_two hu4 1 0).toLp (product u 1 0))
  let d : Plane → ℝ := riesz 1 1 ((memLp_product_two hu4 1 1).toLp (product u 1 1))
  have ha := product_riesz_three hu4 hu6 0 0
  have hb := product_riesz_three hu4 hu6 0 1
  have hc := product_riesz_three hu4 hu6 1 0
  have hd := product_riesz_three hu4 hu6 1 1
  have hm : MemLp ((a + b) + (c + d)) 3 volume := (ha.1.add hb.1).add (hc.1.add hd.1)
  have he : CanonicalL2Pressure.pressure hu4 =ᵐ[volume] ((a + b) + (c + d)) := by
    filter_upwards [pressure_ae_sum hu4] with x hx
    simpa only [Fin.sum_univ_two, Pi.add_apply, a, b, c, d] using hx
  refine ⟨hm.ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he]
  have h1 := RieszLpBounds.norm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 3) ha.1 hb.1
  have h2 := RieszLpBounds.norm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 3) hc.1 hd.1
  have h3 := RieszLpBounds.norm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 3) (ha.1.add hb.1) (hc.1.add hd.1)
  change (eLpNorm ((a + b) + (c + d)) 3 volume).toReal ≤
    (4 * scalarPressureConstant) * (eLpNorm u 6 volume).toReal ^ 2
  have ha' : (eLpNorm a 3 volume).toReal ≤ scalarPressureConstant * (eLpNorm u 6 volume).toReal ^ 2 := ha.2
  have hb' : (eLpNorm b 3 volume).toReal ≤ scalarPressureConstant * (eLpNorm u 6 volume).toReal ^ 2 := hb.2
  have hc' : (eLpNorm c 3 volume).toReal ≤ scalarPressureConstant * (eLpNorm u 6 volume).toReal ^ 2 := hc.2
  have hd' : (eLpNorm d 3 volume).toReal ≤ scalarPressureConstant * (eLpNorm u 6 volume).toReal ^ 2 := hd.2
  linarith

theorem memLp_and_norm_three_of_weak_poisson {u : Plane → Plane} (hu4 : MemLp u 4 volume)
    (hu6 : MemLp u 6 volume) {P : Plane → ℝ} (hP2 : MemLp P 2 volume)
    (hP : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x : Plane, P x * Laplacian.laplacian ψ x) =
        -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x (u x) (u x))) :
    MemLp P 3 volume ∧ (eLpNorm P 3 volume).toReal ≤
      pressureConstant * (eLpNorm u 6 volume).toReal ^ 2 := by
  have he : P =ᵐ[volume] CanonicalL2Pressure.pressure hu4 :=
    WeakHarmonicL2.ae_eq_of_tested_laplacians_eq hP2 (CanonicalL2Pressure.memLp_pressure hu4)
      (fun ψ hψ hc => (hP ψ hψ hc).trans (CanonicalL2Pressure.weak_poisson hu4 hψ hc).2.2.symm)
  have hh := memLp_and_norm_pressure_three hu4 hu6
  refine ⟨hh.1.ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he]
  exact hh.2

def canonicalBound (q M R : ℝ) : ℝ := pressureConstant * CanonicalGlobalLp.l6Bound q M R ^ 2

theorem canonicalBound_pos (q M R : ℝ) : 0 < canonicalBound q M R :=
  mul_pos pressureConstant_pos (sq_pos_of_pos (CanonicalGlobalLp.l6Bound_pos q M R))

theorem canonical_pressure_three {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hs : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    MemLp (CanonicalL2Pressure.pressure
      (CanonicalFarIntegrability.memLp_four_canonicalVelocity hq hω1 hωq hs)) 3 volume ∧
      (eLpNorm (CanonicalL2Pressure.pressure
        (CanonicalFarIntegrability.memLp_four_canonicalVelocity hq hω1 hωq hs)) 3 volume).toReal ≤
          canonicalBound q M R := by
  have hh := memLp_and_norm_pressure_three
    (CanonicalFarIntegrability.memLp_four_canonicalVelocity hq hω1 hωq hs)
    (CanonicalGlobalLp.memLp_six_canonicalVelocity hq hω1 hωq hs)
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg
      (CanonicalGlobalLp.eLpNorm_six_canonicalVelocity_toReal_le hq hω1 hωq hM hs) 2)
    pressureConstant_pos.le

theorem exists_canonical_pressure {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume) {M R : ℝ}
    (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal ≤ M)
    (hs : ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall 0 R → ω y = 0) :
    ∃ P : Plane → ℝ, MemLp P 2 volume ∧ MemLp P 3 volume ∧
      (eLpNorm P 3 volume).toReal ≤ canonicalBound q M R ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun x => P x * Laplacian.laplacian ψ x) volume ∧
        Integrable (fun x => fderiv ℝ (fderiv ℝ ψ) x (canonicalVelocity ω x) (canonicalVelocity ω x)) volume ∧
        (∫ x : Plane, P x * Laplacian.laplacian ψ x) =
          -(∫ x : Plane, fderiv ℝ (fderiv ℝ ψ) x (canonicalVelocity ω x) (canonicalVelocity ω x)) := by
  let hu4 := CanonicalFarIntegrability.memLp_four_canonicalVelocity hq hω1 hωq hs
  have h3 := canonical_pressure_three hq hω1 hωq hM hs
  exact ⟨CanonicalL2Pressure.pressure hu4, CanonicalL2Pressure.memLp_pressure hu4,
    h3.1, h3.2, fun ψ hψ hc => CanonicalL2Pressure.weak_poisson hu4 hψ hc⟩

end EulerLean.Euler.CanonicalL3Pressure
