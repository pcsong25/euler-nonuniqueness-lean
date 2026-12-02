import EulerLean.Euler.BoundedEulerCanonicalWindow

/-!
# Pressure on overlapping bounded Euler windows

The L² pressure solving the spatial Poisson equation is unique in the
whole plane. Identifying its two tested Laplacians gives the quadratic
scaling of the actual pressure representatives at each closed time.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.BoundedEulerCanonicalWindow
open Set MeasureTheory

theorem pressure_overlap {p : ℝ} {hp : 1 < p} {f : Plane → ℝ} {s S : ℝ}
    (hs : 0 < s) (hle : s ≤ S)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {e : LagrangianEulerEvolution p hp (fun x => s * f x)}
    {E : LagrangianEulerEvolution p hp (fun x => S * f x)}
    (he : Regular e) (hE : Regular E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    e.pressure t =ᵐ[volume] (s / S) ^ 2 • E.pressure ((s / S) * t) := by
  let a := s / S
  have hS := hs.trans_le hle
  have ht' := PositiveTimeDilationEvolution.mem_time (div_pos hs hS) ((div_le_one hS).mpr hle) ht
  have hv := (overlap hs hle h1 hTop hc he hE ht).2.2.1
  have hP := he.pressure.2.2.2 t ht
  have hQ := hE.pressure.2.2.2 (a * t) ht'
  apply WeakHarmonicL2.ae_eq_of_tested_laplacians_eq hP.1 (hQ.1.const_smul (a ^ 2))
  intro φ hφ hcomp
  have h := (hP.2.2 φ hφ hcomp).2.2
  have H := (hQ.2.2 φ hφ hcomp).2.2
  have hh (x : Plane) :
      fderiv ℝ (fderiv ℝ φ) x (e.velocity t x) (e.velocity t x) =
        a ^ 2 * fderiv ℝ (fderiv ℝ φ) x (E.velocity (a*t) x) (E.velocity (a*t) x) := by
    rw [congrFun hv x]
    change fderiv ℝ (fderiv ℝ φ) x (a • E.velocity (a*t) x) (a • E.velocity (a*t) x) = _
    simp only [map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc]
  rw [h]
  simp_rw [hh, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, H]
  ring

end EulerLean.Euler.BoundedEulerCanonicalWindow
