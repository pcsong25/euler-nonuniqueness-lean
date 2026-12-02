import EulerLean.Foundation.Plane
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Genuine local lifts of the angle of a nonzero complex path

Source: the locally lifted labeled arguments in Section 2.1, PDF pp. 11–13.
The lift is normalized by dividing by a fixed nonzero base value. Its logarithm
is differentiated only where this ratio lies in the open slit plane. Continuity
at the base point puts the ratios in that plane on an actual neighborhood.
No global continuity or differentiability of principal arguments is asserted.
-/

noncomputable section

namespace EulerLean.Vortex.AngleLift

open Complex Filter Set
open scoped Topology

/-- The angle normalized to the chosen real phase at a fixed base time. -/
def lift (z : ℝ → Plane) (t₀ α₀ : ℝ) (t : ℝ) : ℝ :=
  α₀ + (Complex.log (z t / z t₀)).im

theorem lift_eq_arg (z : ℝ → Plane) (t₀ α₀ t : ℝ) :
    lift z t₀ α₀ t = α₀ + Complex.arg (z t / z t₀) := by
  rw [lift, Complex.log_im]

theorem lift_at_base {z : ℝ → Plane} {t₀ : ℝ} (α₀ : ℝ) (hz₀ : z t₀ ≠ 0) :
    lift z t₀ α₀ t₀ = α₀ := by
  simp [lift, div_self hz₀]

/-- The derivative of the normalized local angle is the actual angular velocity. -/
theorem hasDerivAt_lift {z : ℝ → Plane} {z' : Plane} {t₀ α₀ t : ℝ}
    (hz : HasDerivAt z z' t) (hz₀ : z t₀ ≠ 0)
    (hslit : z t / z t₀ ∈ Complex.slitPlane) :
    HasDerivAt (lift z t₀ α₀) (z' / z t).im t := by
  have hlog := (hz.div_const (z t₀)).clog_real hslit
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hd := him.const_add α₀
  apply hd.congr_deriv
  rw [div_div_div_cancel_right₀ hz₀, Complex.imCLM_apply]

/-- At the base point the normalized ratio is one, so no branch-cut hypothesis remains. -/
theorem hasDerivAt_lift_at_base {z : ℝ → Plane} {z' : Plane} {t₀ α₀ : ℝ}
    (hz : HasDerivAt z z' t₀) (hz₀ : z t₀ ≠ 0) :
    HasDerivAt (lift z t₀ α₀) (z' / z t₀).im t₀ :=
  hasDerivAt_lift hz hz₀ (by simpa only [div_self hz₀] using Complex.one_mem_slitPlane)

/-- Continuity at a nonzero base point gives a genuine neighborhood avoiding the cut. -/
theorem eventually_ratio_mem_slitPlane {z : ℝ → Plane} {t₀ : ℝ}
    (hz : ContinuousAt z t₀) (hz₀ : z t₀ ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, z t / z t₀ ∈ Complex.slitPlane := by
  have hratio := hz.div_const (z t₀)
  have hbase : z t₀ / z t₀ ∈ Complex.slitPlane := by
    simpa only [div_self hz₀] using Complex.one_mem_slitPlane
  exact hratio (Complex.isOpen_slitPlane.mem_nhds hbase)

/-- A derivative available on a neighborhood yields a differentiable lifted angle
on a neighborhood, with its angular-velocity formula at each point. -/
theorem eventually_hasDerivAt_lift {z z' : ℝ → Plane} {t₀ α₀ : ℝ}
    (hz : ContinuousAt z t₀) (hz₀ : z t₀ ≠ 0)
    (hderiv : ∀ᶠ t in 𝓝 t₀, HasDerivAt z (z' t) t) :
    ∀ᶠ t in 𝓝 t₀, HasDerivAt (lift z t₀ α₀) (z' t / z t).im t := by
  filter_upwards [eventually_ratio_mem_slitPlane hz hz₀, hderiv] with t hslit ht
  exact hasDerivAt_lift ht hz₀ hslit

/-- Polar reconstruction for the normalized angle. The identity holds even
away from the chosen branch neighborhood; differentiability is only local. -/
theorem polar_reconstruction {ζ ζ₀ : Plane} {α₀ : ℝ} (hζ₀ : ζ₀ ≠ 0)
    (hphase : ζ₀ = (‖ζ₀‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I)) :
    ζ = (‖ζ‖ : ℂ) *
      Complex.exp (((α₀ + (Complex.log (ζ / ζ₀)).im : ℝ) : ℂ) * Complex.I) := by
  let q : ℂ := ζ / ζ₀
  have hq := Complex.norm_mul_exp_arg_mul_I q
  have hnorm : (‖ζ₀‖ : ℂ) * (‖q‖ : ℂ) = (‖ζ‖ : ℂ) := by
    dsimp [q]
    rw [norm_div, Complex.ofReal_div]
    have hn : (‖ζ₀‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ₀)
    field_simp
  change ζ = (‖ζ‖ : ℂ) *
    Complex.exp (((α₀ + (Complex.log q).im : ℝ) : ℂ) * Complex.I)
  calc
    ζ = ζ₀ * q := by dsimp [q]; field_simp
    _ = ((‖ζ₀‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I)) *
        ((‖q‖ : ℂ) * Complex.exp ((Complex.arg q : ℂ) * Complex.I)) := by
      rw [← hphase, hq]
    _ = (‖ζ‖ : ℂ) *
        Complex.exp (((α₀ + (Complex.log q).im : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.log_im, Complex.ofReal_add, add_mul, Complex.exp_add, ← hnorm]
      ring

theorem lift_polar_reconstruction {z : ℝ → Plane} {t₀ α₀ : ℝ}
    (hz₀ : z t₀ ≠ 0)
    (hphase : z t₀ = (‖z t₀‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I)) (t : ℝ) :
    z t = (‖z t‖ : ℂ) * Complex.exp ((lift z t₀ α₀ t : ℂ) * Complex.I) :=
  polar_reconstruction hz₀ hphase

/-- On an open differentiability domain a nonzero base value admits a genuine
local lifted phase, with the chosen initial value, actual derivative, and polar
reconstruction throughout an open neighborhood. -/
theorem exists_open_lift_neighborhood {z : ℝ → Plane} {t₀ α₀ : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (ht₀ : t₀ ∈ s) (hz : DifferentiableOn ℝ z s) (hz₀ : z t₀ ≠ 0)
    (hphase : z t₀ = (‖z t₀‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I)) :
    ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ U ⊆ s ∧ lift z t₀ α₀ t₀ = α₀ ∧
      ∀ t ∈ U, z t / z t₀ ∈ Complex.slitPlane ∧
        HasDerivAt (lift z t₀ α₀) (deriv z t / z t).im t ∧
          z t = (‖z t‖ : ℂ) * Complex.exp ((lift z t₀ α₀ t : ℂ) * Complex.I) := by
  have hdt₀ := (hz t₀ ht₀).differentiableAt (hs.mem_nhds ht₀)
  have hratio := eventually_ratio_mem_slitPlane hdt₀.continuousAt hz₀
  have hneigh : {t : ℝ | z t / z t₀ ∈ Complex.slitPlane} ∩ s ∈ 𝓝 t₀ :=
    inter_mem hratio (hs.mem_nhds ht₀)
  obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp hneigh
  refine ⟨U, hUopen, htU, fun t ht => (hUsub ht).2, lift_at_base α₀ hz₀, ?_⟩
  intro t ht
  have hts := (hUsub ht).2
  have hdt := (hz t hts).differentiableAt (hs.mem_nhds hts)
  exact ⟨(hUsub ht).1, hasDerivAt_lift hdt.hasDerivAt hz₀ (hUsub ht).1,
    lift_polar_reconstruction hz₀ hphase t⟩

/-- A local lift always exists: its base phase can be chosen as the argument
of the single nonzero base value, without imposing a global argument branch. -/
theorem exists_open_lift_neighborhood_arg {z : ℝ → Plane} {t₀ : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (ht₀ : t₀ ∈ s) (hz : DifferentiableOn ℝ z s) (hz₀ : z t₀ ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ U ⊆ s ∧
      lift z t₀ (Complex.arg (z t₀)) t₀ = Complex.arg (z t₀) ∧
        ∀ t ∈ U, z t / z t₀ ∈ Complex.slitPlane ∧
          HasDerivAt (lift z t₀ (Complex.arg (z t₀))) (deriv z t / z t).im t ∧
            z t = (‖z t‖ : ℂ) *
              Complex.exp ((lift z t₀ (Complex.arg (z t₀)) t : ℂ) * Complex.I) := by
  apply exists_open_lift_neighborhood hs ht₀ hz hz₀
  exact (Complex.norm_mul_exp_arg_mul_I (z t₀)).symm

end EulerLean.Vortex.AngleLift
