/-
Actual scalar angular characteristics from the proved prescribed-field
Osgood construction. The real angular velocity is lifted to a horizontal
plane field. Its imaginary coordinate is proved constant from the true
ODE; pointwise plane inverses therefore restrict to genuine scalar
inverses. The selected angular maps are jointly continuous and every
forward characteristic has the actual scalar derivative.

Continuity, speed and scalar Osgood estimates are explicit genuine field
hypotheses here. Their derivation for the analytic contour, periodicity,
physical boundary correspondence and patch transport are separate steps.
No angular-flow existence or inverse property is an input oracle.
-/
import EulerLean.Euler.IntervalContinuousFlow

noncomputable section
namespace EulerLean.Patch.AngularOsgoodCharacteristics
open Set Filter Euler
open scoped Topology

def lift (q : ℝ→ℝ→ℝ) (t : ℝ) (z : Plane) : Plane := (q t z.re:ℂ)
def forward (T : ℝ) (q : ℝ→ℝ→ℝ) (t a : ℝ) : ℝ :=
  (IntervalContinuousFlow.forward T (lift q) t (a:ℂ)).re
def inverse (T : ℝ) (q : ℝ→ℝ→ℝ) (t a : ℝ) : ℝ :=
  (IntervalContinuousFlow.inverse T (lift q) t (a:ℂ)).re

theorem continuous_lift {q : ℝ→ℝ→ℝ} {T : ℝ}
    (hq : ContinuousOn (Function.uncurry q) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (lift q)) (Icc 0 T ×ˢ univ) := by
  have hm : Continuous (fun p:ℝ×Plane=>(p.1,p.2.re)) := by fun_prop
  exact Complex.continuous_ofReal.comp_continuousOn
    (hq.comp hm.continuousOn (fun p hp=>⟨hp.1,mem_univ _⟩))

theorem speed_lift {q : ℝ→ℝ→ℝ} {T U : ℝ}
    (hq : ∀t∈Icc (0:ℝ) T,∀a,|q t a|≤U) :
    ∀t∈Icc (0:ℝ) T,∀z,‖lift q t z‖≤U := by
  intro t ht z
  simpa only [lift,Complex.norm_real,Real.norm_eq_abs] using hq t ht z.re

theorem modulus_lift {q : ℝ→ℝ→ℝ} {T A C : ℝ} (hA : 0<A) (hC : 0≤C)
    (hq : ∀t∈Icc (0:ℝ) T,∀a b,|a-b|≤A→
      |q t a-q t b|≤C*Osgood.osgoodModulus A |a-b|) :
    ∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤A→
      ‖lift q t x-lift q t y‖≤C*Osgood.osgoodModulus A ‖x-y‖ := by
  intro t ht x y hxy
  have hr : |x.re-y.re|≤‖x-y‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x-y)
  have hh := hq t ht x.re y.re (hr.trans hxy)
  have hm := Osgood.monotoneOn_osgoodModulus hA
    (show |x.re-y.re|∈Icc (0:ℝ) A from ⟨abs_nonneg _,hr.trans hxy⟩)
    (show ‖x-y‖∈Icc (0:ℝ) A from ⟨norm_nonneg _,hxy⟩) hr
  simpa only [lift,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
    hh.trans (mul_le_mul_of_nonneg_left hm hC)

section Field
variable {T U A C : ℝ} {q : ℝ→ℝ→ℝ}
    (hT : 0<T) (hU : 0≤U) (hA : 0<A) (hC : 0≤C)
    (hrange : 1+2*U*T≤A)
    (hq : ContinuousOn (Function.uncurry q) (Icc 0 T ×ˢ univ))
    (hspeed : ∀t∈Icc (0:ℝ) T,∀a,|q t a|≤U)
    (hmod : ∀t∈Icc (0:ℝ) T,∀a b,|a-b|≤A→
      |q t a-q t b|≤C*Osgood.osgoodModulus A |a-b|)
include hT hU hA hC hrange hq hspeed hmod

theorem imaginary_twoTime {s t : ℝ} (hs : s∈Icc (0:ℝ) T)
    (ht : t∈Icc (0:ℝ) T) (z : Plane) :
    (IntervalContinuousFlow.twoTimeFlow T (lift q) t s z).im=z.im := by
  let F := Flow.normalizedVelocity T (lift q)
  have hu : 0≤T*U := mul_nonneg hT.le hU
  have hc : 0≤T*C := mul_nonneg hT.le hC
  have hf := IntervalContinuousFlow.normalized_continuous hT (continuous_lift hq)
  have hv := IntervalContinuousFlow.normalized_speed hT (speed_lift hspeed)
  have hm := IntervalContinuousFlow.normalized_modulus hT (modulus_lift hA hC hmod)
  have hr : 2*(T*U)≤A := by nlinarith
  have hs' := IntervalContinuousFlow.normalized_mem hT hs
  have ht' := IntervalContinuousFlow.normalized_mem hT ht
  let f : ℝ→Plane := fun r=>Osgood.twoTimeFlow F r (s/T) z
  have hcf : ContDiff ℝ 1 f := Osgood.twoTimeFlow_contDiff hu hA hc hr hf hv hm hs' z
  have hd (r:ℝ) (hr':r∈Icc (0:ℝ) 1) : HasDerivAt (fun v=>(f v).im) 0 r := by
    have hj := Osgood.twoTimeFlow_hasDerivAt hu hA hc hr hf hv hm hs' hr' z
    simpa only [F,f,Function.comp_def,Complex.imCLM_apply,Flow.normalizedVelocity,lift,Complex.smul_im,Complex.ofReal_im,smul_eq_mul,mul_zero]
      using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hj
  have he := constant_of_has_deriv_right_zero (Complex.continuous_im.comp hcf.continuous).continuousOn
    (fun r hr'=>(hd r ⟨hr'.1,hr'.2.le⟩).hasDerivWithinAt)
  have hfs : (f (s/T)).im=z.im := by
    exact congrArg Complex.im (Osgood.twoTimeFlow_diag hu hA hc hr hf hv hm hs' z)
  change (f (t/T)).im=z.im
  exact (he _ ht').trans ((he _ hs').symm.trans hfs)

theorem coe_forward {t : ℝ} (ht:t∈Icc (0:ℝ) T) (a:ℝ) :
    ((forward T q t a):ℂ)=IntervalContinuousFlow.forward T (lift q) t (a:ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [forward,IntervalContinuousFlow.forward,Complex.ofReal_im] using
      (imaginary_twoTime hT hU hA hC hrange hq hspeed hmod ⟨le_rfl,hT.le⟩ ht (a:ℂ)).symm

theorem coe_inverse {t : ℝ} (ht:t∈Icc (0:ℝ) T) (a:ℝ) :
    ((inverse T q t a):ℂ)=IntervalContinuousFlow.inverse T (lift q) t (a:ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [inverse,IntervalContinuousFlow.inverse,Complex.ofReal_im] using
      (imaginary_twoTime hT hU hA hC hrange hq hspeed hmod ht ⟨le_rfl,hT.le⟩ (a:ℂ)).symm

theorem continuous_forward_inverse :
    Continuous (fun p:Icc (0:ℝ) T×ℝ=>forward T q p.1 p.2) ∧
    Continuous (fun p:Icc (0:ℝ) T×ℝ=>inverse T q p.1 p.2) := by
  have hh := IntervalContinuousFlow.continuous_forward_inverse hT hU hA hC hrange
    (continuous_lift hq) (speed_lift hspeed) (modulus_lift hA hC hmod)
  have hp : Continuous (fun p:Icc (0:ℝ) T×ℝ=>(p.1,(p.2:ℂ))) := by fun_prop
  exact ⟨Complex.continuous_re.comp (hh.1.comp hp),Complex.continuous_re.comp (hh.2.comp hp)⟩

theorem forward_zero (a:ℝ) : forward T q 0 a=a := by
  exact congrArg Complex.re (IntervalContinuousFlow.forward_zero hT hU hA hC hrange
    (continuous_lift hq) (speed_lift hspeed) (modulus_lift hA hC hmod) (a:ℂ))

theorem hasDerivAt_forward {t:ℝ} (ht:t∈Icc (0:ℝ) T) (a:ℝ) :
    HasDerivAt (fun s=>forward T q s a) (q t (forward T q t a)) t := by
  have hh := IntervalContinuousFlow.hasDerivAt_forward hT hU hA hC hrange
    (continuous_lift hq) (speed_lift hspeed) (modulus_lift hA hC hmod) ht (a:ℂ)
  simpa only [forward,lift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using!
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh

theorem inverse_identities {t:ℝ} (ht:t∈Icc (0:ℝ) T) (a:ℝ) :
    inverse T q t (forward T q t a)=a ∧ forward T q t (inverse T q t a)=a := by
  have hh := IntervalContinuousFlow.inverse_identities hT hU hA hC hrange
    (continuous_lift hq) (speed_lift hspeed) (modulus_lift hA hC hmod) ht (a:ℂ)
  constructor
  · change (IntervalContinuousFlow.inverse T (lift q) t (↑(forward T q t a))).re=a
    rw [coe_forward hT hU hA hC hrange hq hspeed hmod ht a,hh.1]
    rfl
  · change (IntervalContinuousFlow.forward T (lift q) t (↑(inverse T q t a))).re=a
    rw [coe_inverse hT hU hA hC hrange hq hspeed hmod ht a,hh.2]
    rfl

theorem bijective_forward {t:ℝ} (ht:t∈Icc (0:ℝ) T) : Function.Bijective (forward T q t) := by
  have hl : Function.LeftInverse (inverse T q t) (forward T q t) :=
    fun a=>(inverse_identities hT hU hA hC hrange hq hspeed hmod ht a).1
  have hr : Function.RightInverse (inverse T q t) (forward T q t) :=
    fun a=>(inverse_identities hT hU hA hC hrange hq hspeed hmod ht a).2
  exact ⟨hl.injective,hr.surjective⟩
end Field
end EulerLean.Patch.AngularOsgoodCharacteristics
