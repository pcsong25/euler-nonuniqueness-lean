import EulerLean.Euler.CanonicalL2Pressure
import EulerLean.Euler.BoundedEulerGlobalL4Continuity

/-!
# Actual continuity of the real L2 pressure classes

The actual strong L4 velocity path gives genuine L2 coordinate-product
paths. Fixed measure-preserving Euclidean coordinate changes, complex
embedding, the bounded double-Riesz operators, finite sums, real projection
and the inverse coordinate change prove pressure-class continuity.

Every pressure class is constructed from its actual finite L4 velocity
slice. No desired pressure continuity is an input. This is continuity of
the quotient classes only: a jointly measurable spacetime representative
of this path is a separate construction, not asserted for selected Lp
coercions here. No L3 pressure estimate or momentum equation is claimed.
-/

noncomputable section

namespace EulerLean.Euler.PressureClassContinuity

open Set Filter MeasureTheory PlaneMeasure PDE.Analysis.Fourier
open scoped ENNReal Topology

abbrev Time := Icc (0 : ℝ) 1
abbrev Space := EuclideanSpace ℝ (Fin 2)

/-- The actual real pressure class at each physical time. -/
def pressureClass {u : ℝ → Plane → Plane} (hu : StrongLpPath u 4 (by norm_num) volume)
    (t : Time) : Lp ℝ 2 (volume : Measure Plane) :=
  (CanonicalL2Pressure.memLp_pressure (hu.memLp t t.2)).toLp
    (CanonicalL2Pressure.pressure (hu.memLp t t.2))

theorem coeFn_pressureClass {u : ℝ → Plane → Plane} (hu : StrongLpPath u 4 (by norm_num) volume)
    (t : Time) : (pressureClass hu t : Plane → ℝ) =ᵐ[volume]
      CanonicalL2Pressure.pressure (hu.memLp t t.2) :=
  (CanonicalL2Pressure.memLp_pressure (hu.memLp t t.2)).coeFn_toLp

theorem norm_pressureClass_le {u : ℝ → Plane → Plane} (hu : StrongLpPath u 4 (by norm_num) volume)
    (t : Time) : ‖pressureClass hu t‖ ≤ 4 * (eLpNorm (u t) 4 volume).toReal ^ 2 := by
  rw [pressureClass, Lp.norm_toLp]
  exact CanonicalL2Pressure.norm_pressure_le (hu.memLp t t.2)

/-- The genuine coordinate products are continuous in complex L2 after
the fixed measure-preserving domain change and the real embedding. -/
theorem continuous_coordinate_productClass {u : ℝ → Plane → Plane}
    (hu : StrongLpPath u 4 (by norm_num) volume) (i j : Fin 2) :
    Continuous (fun t : Time => L2PressurePoisson.productL2
      (CanonicalL2Pressure.memLp_coordinateVelocity (hu.memLp t t.2)) i j) := by
  let l (k : Fin 2) : Plane →L[ℝ] ℝ := (EuclideanSpace.proj k).comp
    euclideanCoordinates.toContinuousLinearEquiv.toContinuousLinearMap
  have hp := BoundedEulerGlobalL4Continuity.strongLp_two_linear_product hu (l i) (l j)
  let a (t : Time) : Lp ℝ 2 (volume : Measure Plane) :=
    (hp.memLp t t.2).toLp (fun x => l i (u t x) * l j (u t x))
  let pull : Lp ℝ 2 (volume : Measure Plane) → Lp ℝ 2 (volume : Measure Space) :=
    Lp.compMeasurePreserving euclideanCoordinates.symm euclideanCoordinates_symm_measurePreserving
  have hpc : Continuous pull :=
    (Lp.isometry_compMeasurePreserving euclideanCoordinates_symm_measurePreserving).continuous
  have hc : Continuous (fun t : Time => (Complex.ofRealCLM.compLpL 2 (volume : Measure Space)) (pull (a t))) :=
    (Complex.ofRealCLM.compLpL 2 (volume : Measure Space)).continuous.comp (hpc.comp hp.continuous)
  apply hc.congr
  intro t
  apply Lp.ext
  have hembed : ((Complex.ofRealCLM.compLpL 2 (volume : Measure Space)) (pull (a t)) : Space → ℂ) =ᵐ[volume]
      fun y => (pull (a t) y : ℂ) := Complex.ofRealCLM.coeFn_compLpL _
  have hpull : (pull (a t) : Space → ℝ) =ᵐ[volume] fun y => a t (euclideanCoordinates.symm y) :=
    Lp.coeFn_compMeasurePreserving _ euclideanCoordinates_symm_measurePreserving
  have hrep := euclideanCoordinates_symm_measurePreserving.quasiMeasurePreserving.ae
    (hp.memLp t t.2).coeFn_toLp
  filter_upwards [hembed, hpull, hrep, L2PressurePoisson.coeFn_productL2
      (CanonicalL2Pressure.memLp_coordinateVelocity (hu.memLp t t.2)) i j] with y hE hP hA hQ
  rw [hE, hP, hA, hQ]
  rfl

/-- Actual bounded double-Riesz operators and finite sums give the complex
pressure-class path on Euclidean space. -/
theorem continuous_complexPressure_coordinate {u : ℝ → Plane → Plane}
    (hu : StrongLpPath u 4 (by norm_num) volume) :
    Continuous (fun t : Time => L2PressurePoisson.complexPressure
      (CanonicalL2Pressure.memLp_coordinateVelocity (hu.memLp t t.2))) := by
  change Continuous (fun t : Time => ∑ i : Fin 2, ∑ j : Fin 2,
    doubleRiesz i j (L2PressurePoisson.productL2
      (CanonicalL2Pressure.memLp_coordinateVelocity (hu.memLp t t.2)) i j))
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (doubleRiesz i j).continuous.comp (continuous_coordinate_productClass hu i j)

/-- The actual physical-plane pressure classes are continuous, with the
real part and both coordinate changes justified on the quotient spaces. -/
theorem continuous_pressureClass {u : ℝ → Plane → Plane}
    (hu : StrongLpPath u 4 (by norm_num) volume) : Continuous (pressureClass hu) := by
  let q (t : Time) : Lp ℂ 2 (volume : Measure Space) :=
    L2PressurePoisson.complexPressure (CanonicalL2Pressure.memLp_coordinateVelocity (hu.memLp t t.2))
  let re : Lp ℂ 2 (volume : Measure Space) →L[ℝ] Lp ℝ 2 (volume : Measure Space) :=
    Complex.reCLM.compLpL 2 (volume : Measure Space)
  let pull : Lp ℝ 2 (volume : Measure Space) → Lp ℝ 2 (volume : Measure Plane) :=
    Lp.compMeasurePreserving euclideanCoordinates euclideanCoordinates_measurePreserving
  have hpc : Continuous pull :=
    (Lp.isometry_compMeasurePreserving euclideanCoordinates_measurePreserving).continuous
  have hc : Continuous (fun t : Time => pull (re (q t))) :=
    hpc.comp (re.continuous.comp (continuous_complexPressure_coordinate hu))
  apply hc.congr
  intro t
  apply Lp.ext
  have hP : (pull (re (q t)) : Plane → ℝ) =ᵐ[volume] fun x => re (q t) (euclideanCoordinates x) :=
    Lp.coeFn_compMeasurePreserving _ euclideanCoordinates_measurePreserving
  have hR : (re (q t) : Space → ℝ) =ᵐ[volume] fun y => (q t y).re :=
    Complex.reCLM.coeFn_compLpL _
  have hR' := euclideanCoordinates_measurePreserving.quasiMeasurePreserving.ae hR
  filter_upwards [hP, hR', coeFn_pressureClass hu t]
    with x hpull hre hactual
  rw [hpull, hre, hactual]
  rfl

end EulerLean.Euler.PressureClassContinuity
