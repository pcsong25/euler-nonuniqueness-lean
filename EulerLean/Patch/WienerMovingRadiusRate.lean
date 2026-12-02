/-
Actual finite weighted norm rates for the source PDF86 Galerkin estimate.
A purely imaginary scalar self frequency contributes zero to the norm
rate, proved from the genuine norm-square chain rule. Zero coefficients
are handled as actual minima, not by dividing by their norms. The moving
analytic weight is differentiated literally. These are analytic rate
lemmas for genuine differentiable coefficient paths, not an assumed
Galerkin estimate, contour solution or uniform lifespan.
-/
import EulerLean.Patch.WienerCoupledGalerkinBounds
import EulerLean.Euler.FlowWeakTransport
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace EulerLean.Patch.WienerMovingRadiusRate
open Set Filter MeasureTheory CircularMultiplier
open scoped RealInnerProductSpace

theorem inner_skew (z F : ℂ) (ω : ℝ) :
    inner ℝ z ((Complex.I*(ω:ℂ))*z+F)=inner ℝ z F := by
  have he : (Complex.I*(ω:ℂ))*z=ω • (Complex.I • z) := by
    simp only [Complex.real_smul,smul_eq_mul]
    ring
  have hi : inner ℝ z (Complex.I • z)=0 := by
    norm_num [smul_eq_mul]
    ring
  rw [he,inner_add_right,real_inner_smul_right,hi,mul_zero,zero_add]

theorem norm_deriv_le {z : ℝ → ℂ} {F : ℂ} {ω t : ℝ}
    (hz : HasDerivAt z ((Complex.I*(ω:ℂ))*z t+F) t) :
    deriv (fun s => ‖z s‖) t≤‖F‖ := by
  by_cases hzero : z t=0
  · have hm : IsLocalMin (fun s => ‖z s‖) t :=
      Eventually.of_forall (fun s => by simpa only [hzero,norm_zero] using norm_nonneg (z s))
    rw [hm.deriv_eq_zero]
    exact norm_nonneg F
  · have hd := hz.differentiableAt.norm ℂ hzero
    have hsq := (hd.hasDerivAt.pow 2).unique hz.norm_sq
    rw [inner_skew] at hsq
    have hb := real_inner_le_norm (z t) F
    have hn : 0<‖z t‖ := norm_pos_iff.mpr hzero
    simp only [show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat] at hsq
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith only [hsq,hb]

theorem hasDerivAt_weight (ρ₀ v t : ℝ) (m : ℤ) :
    HasDerivAt (fun s => weight (ρ₀-v*s) 1 m)
      (-v* |(m:ℝ)| *weight (ρ₀-v*t) 1 m) t := by
  have hh := ((((hasDerivAt_const t ρ₀).sub ((hasDerivAt_id t).const_mul v)).mul_const |(m:ℝ)|).exp).const_mul
    (1+|(m:ℝ)|)
  convert! hh using 1
  · funext s
    simp only [weight,pow_one,Pi.sub_apply,id_eq]
  · simp only [weight,pow_one,Pi.sub_apply,id_eq]
    ring


def energy (s : Finset ℤ) (ρ : ℝ) (z : ℤ → ℂ) : ℝ :=
  ∑ m∈s,weight ρ 1 m*‖z m‖
def dissipation (s : Finset ℤ) (ρ : ℝ) (z : ℤ → ℂ) : ℝ :=
  ∑ m∈s,|(m:ℝ)| *(weight ρ 1 m*‖z m‖)

theorem finite_energy_deriv_le (s : Finset ℤ) {z : ℤ → ℝ → ℂ} {F : ℤ → ℂ} {ω : ℤ → ℝ}
    {ρ₀ v t : ℝ}
    (hz : ∀ m∈s,HasDerivAt (z m) ((Complex.I*(ω m:ℂ))*z m t+F m) t)
    (hn : ∀ m∈s,DifferentiableAt ℝ (fun a => ‖z m a‖) t) :
    deriv (fun a => energy s (ρ₀-v*a) (fun m => z m a)) t≤
      -v*dissipation s (ρ₀-v*t) (fun m => z m t)+energy s (ρ₀-v*t) F := by
  have hd := HasDerivAt.fun_sum (fun m hm => (hasDerivAt_weight ρ₀ v t m).fun_mul (hn m hm).hasDerivAt)
  change HasDerivAt (fun a => energy s (ρ₀-v*a) (fun m => z m a)) _ t at hd
  rw [hd.deriv]
  calc
    _ ≤ ∑ m∈s,((-v* |(m:ℝ)| *weight (ρ₀-v*t) 1 m)*‖z m t‖+
        weight (ρ₀-v*t) 1 m*‖F m‖) := by
      apply Finset.sum_le_sum
      intro m hm
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (norm_deriv_le (hz m hm)) (weight_pos (ρ₀-v*t) 1 m).le)
    _ = _ := by
      simp only [energy,dissipation,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      ring

theorem high_dissipation (s : Finset ℤ) (hhigh : ∀ m∈s,2≤|(m:ℝ)|) (ρ : ℝ) (z : ℤ → ℂ) :
    (2/3:ℝ)*(∑ m∈s,weight ρ 2 m*‖z m‖)≤dissipation s ρ z := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hh : (2/3:ℝ)*(1+|(m:ℝ)|)≤|(m:ℝ)| := by linarith only [hhigh m hm]
  have hb := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg (z m)))
  calc
    (2/3:ℝ)*(weight ρ 2 m*‖z m‖)=((2/3:ℝ)*(1+|(m:ℝ)|))*(weight ρ 1 m*‖z m‖) := by
      simp only [weight,pow_one,pow_two]
      ring
    _ ≤ _ := hb

theorem finite_energy_second_order (s : Finset ℤ) (hhigh : ∀ m∈s,2≤|(m:ℝ)|)
    {z : ℤ → ℝ → ℂ} {F : ℤ → ℂ} {ω : ℤ → ℝ} {ρ₀ v t : ℝ} (hv : 0≤v)
    (hz : ∀ m∈s,HasDerivAt (z m) ((Complex.I*(ω m:ℂ))*z m t+F m) t)
    (hn : ∀ m∈s,DifferentiableAt ℝ (fun a => ‖z m a‖) t) :
    deriv (fun a => energy s (ρ₀-v*a) (fun m => z m a)) t≤
      -(2/3:ℝ)*v*(∑ m∈s,weight (ρ₀-v*t) 2 m*‖z m t‖)+energy s (ρ₀-v*t) F := by
  have hh := mul_le_mul_of_nonneg_left (high_dissipation s hhigh (ρ₀-v*t) (fun m => z m t)) hv
  have hb := finite_energy_deriv_le s (ρ₀:=ρ₀) (v:=v) hz hn
  nlinarith only [hb,hh]


theorem norm_ac {z : ℝ → ℂ} {a b : ℝ}
    (hz : ContDiffOn ℝ 1 z (uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun t => ‖z t‖) a b :=
  Euler.absolutelyContinuousOnInterval_comp_lipschitz hz.absolutelyContinuousOnInterval lipschitzWith_one_norm

theorem energy_ac (s : Finset ℤ) {z : ℤ → ℝ → ℂ} (ρ₀ v a b : ℝ)
    (hz : ∀ m∈s,ContDiffOn ℝ 1 (z m) (uIcc a b)) :
    AbsolutelyContinuousOnInterval (fun t => energy s (ρ₀-v*t) (fun m => z m t)) a b := by
  have hterm (m : ℤ) (hm : m∈s) : AbsolutelyContinuousOnInterval
      (fun t => weight (ρ₀-v*t) 1 m*‖z m t‖) a b := by
    have hw : ContDiff ℝ 1 (fun t => weight (ρ₀-v*t) 1 m) := by
      unfold weight
      simp only [pow_one]
      fun_prop
    exact hw.contDiffOn.absolutelyContinuousOnInterval.fun_mul (norm_ac (hz m hm))
  have hsum (q : Finset ℤ) (hq : q⊆s) : AbsolutelyContinuousOnInterval
      (fun t => energy q (ρ₀-v*t) (fun m => z m t)) a b := by
    induction q using Finset.induction_on with
    | empty =>
        simpa only [energy,Finset.sum_empty] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ))).contDiffOn.absolutelyContinuousOnInterval
    | @insert m q hm hqih =>
        have hr := hqih (fun j hj => hq (Finset.mem_insert_of_mem hj))
        convert! (hterm m (hq (Finset.mem_insert_self m q))).add hr using 1
        funext t
        simp only [energy,Finset.sum_insert hm,Pi.add_apply]
  exact hsum s (fun _ h => h)

theorem ae_energy_deriv_le (s : Finset ℤ) (hhigh : ∀ m∈s,2≤|(m:ℝ)|)
    {z F : ℤ → ℝ → ℂ} {ω : ℤ → ℝ} {ρ₀ v a b : ℝ} (hv : 0≤v)
    (hC : ∀ m∈s,ContDiffOn ℝ 1 (z m) (uIcc a b))
    (hz : ∀ t∈uIcc a b,∀ m∈s,HasDerivAt (z m) ((Complex.I*(ω m:ℂ))*z m t+F m t) t) :
    ∀ᵐ t ∂volume,t∈uIcc a b →
      deriv (fun u => energy s (ρ₀-v*u) (fun m => z m u)) t≤
        -(2/3:ℝ)*v*(∑ m∈s,weight (ρ₀-v*t) 2 m*‖z m t‖)+energy s (ρ₀-v*t) (fun m => F m t) := by
  have hd : ∀ᵐ t ∂volume,∀ m∈s,t∈uIcc a b → DifferentiableAt ℝ (fun u => ‖z m u‖) t :=
    (eventually_all_finset s).mpr (fun m hm => (norm_ac (hC m hm)).ae_differentiableAt)
  filter_upwards [hd] with t ht
  intro htab
  exact finite_energy_second_order s hhigh hv (hz t htab) (fun m hm => ht m hm htab)

end EulerLean.Patch.WienerMovingRadiusRate
