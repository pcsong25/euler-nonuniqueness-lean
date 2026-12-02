import EulerLean.Euler.CanonicalAEIntegrability
import EulerLean.Euler.CanonicalBounds
import EulerLean.Foundation.KernelFarIntegrability
import EulerLean.Foundation.FiniteENNRealYoungConvolution
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Static global canonical Lsigma packet from original L1 and La,
1<a<2, with ONLY sigma=a+1. Original AE-integrable rows come first; the
measurable vorticity representative is internal, and actual integration
variable AE equality transfers each fixed-x canonical integral. Near and
far finite Young bounds give true finite ENNReal and real norms.
No support, desired integrability/norm, path, Riesz, pressure or PDE input.
Source: pinned PDF3 canonical K=x-perp/|x|^2; no pressure theorem here.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalGlobalSmallExponent
open Set Filter MeasureTheory
open scoped ENNReal

theorem bound {a : ℝ} (ha : 1<a) (ha2 : a<2)
    {ω : Plane→ℝ} (h1 : MemLp ω 1 volume) (haω : MemLp ω (ENNReal.ofReal a) volume) :
    let σ:=a+1
    let b:=a*(a+1)/(a*(a+1)-1)
    let near:Plane→Plane:=(Metric.ball (0:Plane) 1).indicator kernel
    let far:Plane→Plane:=(Metric.ball (0:Plane) 1)ᶜ.indicator kernel
    (∀ᵐ x ∂(volume:Measure Plane), Integrable (fun y:Plane=>ω y • kernel (x-y)) volume) ∧
    MemLp near (ENNReal.ofReal b) volume ∧ MemLp far (ENNReal.ofReal σ) volume ∧
    MemLp (canonicalVelocity ω) (ENNReal.ofReal σ) volume ∧
    eLpNorm (canonicalVelocity ω) (ENNReal.ofReal σ) volume ≤
      eLpNorm near (ENNReal.ofReal b) volume * eLpNorm ω (ENNReal.ofReal a) volume +
        eLpNorm far (ENNReal.ofReal σ) volume * eLpNorm ω 1 volume ∧
    (eLpNorm (canonicalVelocity ω) (ENNReal.ofReal σ) volume).toReal ≤
      (eLpNorm near (ENNReal.ofReal b) volume).toReal * (eLpNorm ω (ENNReal.ofReal a) volume).toReal +
        (eLpNorm far (ENNReal.ofReal σ) volume).toReal * (eLpNorm ω 1 volume).toReal := by
  dsimp only
  have hRows:=CanonicalAEIntegrability.integrable_rows h1
  let σ:=a+1
  let b:=a*(a+1)/(a*(a+1)-1)
  let near:Plane→Plane:=(Metric.ball (0:Plane) 1).indicator kernel
  let far:Plane→Plane:=(Metric.ball (0:Plane) 1)ᶜ.indicator kernel
  have ha0:0<a:=zero_lt_one.trans ha
  have hσ:2<σ:=by dsimp only [σ]; linarith
  have hσ0:0<σ:=(by norm_num : (0:ℝ)<2).trans hσ
  have hσ1:1≤ENNReal.ofReal σ:=by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ)≤σ)
  have hprod:2<a*(a+1):=by
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0<a+2 by linarith)]
  have hden:0<a*(a+1)-1:=by linarith
  have hb0:0<b:=div_pos (by linarith) hden
  have hb2:b<2:=(div_lt_iff₀ hden).mpr (by nlinarith)
  have hRel:1/b+1/a=1+1/σ:=by
    dsimp only [b,σ]
    field_simp [ha0.ne',show a+1≠0 by linarith,hden.ne']; ring
  have haσ:a≤σ:=by dsimp only [σ]; linarith
  have hn:MemLp near (ENNReal.ofReal b) volume:=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr
      (memLp_kernel_ball_of_lt_two hb0 hb2 1)
  have hf:MemLp far (ENNReal.ofReal σ) volume:=KernelFarIntegrability.memLp_kernel_far hσ
  have hnm:Measurable near:=measurable_kernel.indicator Metric.isOpen_ball.measurableSet
  have hfm:Measurable far:=measurable_kernel.indicator Metric.isOpen_ball.measurableSet.compl
  let ω0:=h1.aestronglyMeasurable.mk ω
  have hω0m:Measurable ω0:=h1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hEq:ω =ᵐ[volume] ω0:=h1.aestronglyMeasurable.ae_eq_mk
  have hRowEq (x:Plane) : (fun y:Plane=>ω y • kernel (x-y)) =ᵐ[volume]
      (fun y:Plane=>ω0 y • kernel (x-y)):=by
    filter_upwards [hEq] with y hy
    rw [hy]
  have hRows0:∀ᵐ x ∂(volume:Measure Plane),Integrable (fun y:Plane=>ω0 y • kernel (x-y)) volume:=
    hRows.mono (fun x hx=>hx.congr (hRowEq x))
  have hCan (x:Plane):canonicalVelocity ω x=canonicalVelocity ω0 x:=integral_congr_ae (hRowEq x)
  let Fn:Plane→ℝ≥0∞:=fun x=>∫⁻ y:Plane, ‖near (x-y)‖ₑ*‖ω0 y‖ₑ
  let Ff:Plane→ℝ≥0∞:=fun x=>∫⁻ y:Plane, ‖far (x-y)‖ₑ*‖ω0 y‖ₑ
  have hJointN:Measurable (fun z:Plane×Plane=>‖near (z.1-z.2)‖ₑ*‖ω0 z.2‖ₑ):=by fun_prop
  have hJointF:Measurable (fun z:Plane×Plane=>‖far (z.1-z.2)‖ₑ*‖ω0 z.2‖ₑ):=by fun_prop
  have hFnm:Measurable Fn:=hJointN.lintegral_prod_right
  have hFfm:Measurable Ff:=hJointF.lintegral_prod_right
  have hYoungN:eLpNorm Fn (ENNReal.ofReal σ) volume≤
      eLpNorm near (ENNReal.ofReal b) volume*eLpNorm ω (ENNReal.ofReal a) volume:=by
    have hY:=FiniteENNRealYoungConvolution.eLpNorm_lintegral_convolution_le
      (volume:Measure Plane) hb0 ha0 (hb2.le.trans hσ.le) haσ hRel hnm.enorm hω0m.enorm
    simpa only [Fn,eLpNorm_enorm,←eLpNorm_congr_ae hEq] using hY
  have hYoungF:eLpNorm Ff (ENNReal.ofReal σ) volume≤
      eLpNorm far (ENNReal.ofReal σ) volume*eLpNorm ω 1 volume:=by
    have hY:=FiniteENNRealYoungConvolution.eLpNorm_lintegral_convolution_le
      (volume:Measure Plane) hσ0 (by norm_num : (0:ℝ)<1) le_rfl (by linarith : (1:ℝ)≤σ)
      (by norm_num; ring : 1/σ+1/(1:ℝ)=1+1/σ) hfm.enorm hω0m.enorm
    simpa only [Ff,ENNReal.ofReal_one,eLpNorm_enorm,←eLpNorm_congr_ae hEq] using hY
  have hK (z:Plane):‖kernel z‖ₑ≤‖near z‖ₑ+‖far z‖ₑ:=by
    by_cases hz:z∈Metric.ball (0:Plane) 1 <;> simp [near,far,hz]
  have hPoint:∀ᵐ x ∂(volume:Measure Plane),‖canonicalVelocity ω x‖ₑ≤Fn x+Ff x:=by
    filter_upwards [hRows0] with x hx
    rw [hCan]
    calc
      _≤∫⁻ y:Plane, ‖ω0 y • kernel (x-y)‖ₑ:=
        enorm_integral_le_lintegral_enorm (fun y:Plane=>ω0 y • kernel (x-y))
      _=(∫⁻ y:Plane, ‖kernel (x-y)‖ₑ*‖ω0 y‖ₑ):=by
        simp_rw [enorm_smul]; congr 1; funext y; exact mul_comm _ _
      _≤∫⁻ y:Plane, (‖near (x-y)‖ₑ+‖far (x-y)‖ₑ)*‖ω0 y‖ₑ:=
        lintegral_mono fun y=>mul_le_mul' (hK (x-y)) le_rfl
      _=Fn x+Ff x:=by
        simp_rw [add_mul]
        exact lintegral_add_left (by fun_prop) _
  have hBound:eLpNorm (canonicalVelocity ω) (ENNReal.ofReal σ) volume≤
      eLpNorm near (ENNReal.ofReal b) volume*eLpNorm ω (ENNReal.ofReal a) volume+
        eLpNorm far (ENNReal.ofReal σ) volume*eLpNorm ω 1 volume:=by
    calc
      _≤eLpNorm (fun x:Plane=>Fn x+Ff x) (ENNReal.ofReal σ) volume:=by
        apply eLpNorm_mono_enorm_ae
        simpa only [enorm_eq_self] using hPoint
      _≤eLpNorm Fn (ENNReal.ofReal σ) volume+eLpNorm Ff (ENNReal.ofReal σ) volume:=
        eLpNorm_add_le hFnm.aestronglyMeasurable hFfm.aestronglyMeasurable hσ1
      _≤_:=add_le_add hYoungN hYoungF
  have hFinite:eLpNorm near (ENNReal.ofReal b) volume*eLpNorm ω (ENNReal.ofReal a) volume+
      eLpNorm far (ENNReal.ofReal σ) volume*eLpNorm ω 1 volume<⊤:=by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hn.eLpNorm_lt_top haω.eLpNorm_lt_top,
      ENNReal.mul_lt_top hf.eLpNorm_lt_top h1.eLpNorm_lt_top⟩
  have hu:MemLp (canonicalVelocity ω) (ENNReal.ofReal σ) volume:=
    ⟨aestronglyMeasurable_canonicalVelocity h1.aestronglyMeasurable,hBound.trans_lt hFinite⟩
  refine ⟨hRows,hn,hf,hu,hBound,?_⟩
  have hReal:=ENNReal.toReal_mono hFinite.ne hBound
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hn.eLpNorm_ne_top haω.eLpNorm_ne_top)
      (ENNReal.mul_ne_top hf.eLpNorm_ne_top h1.eLpNorm_ne_top),ENNReal.toReal_mul,ENNReal.toReal_mul] at hReal
  exact hReal

end EulerLean.Euler.CanonicalGlobalSmallExponent
