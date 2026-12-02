import EulerLean.Euler.CanonicalAEIntegrability
import EulerLean.Euler.CanonicalBounds
import EulerLean.Foundation.FiniteENNRealYoungConvolution
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Actual local L2 canonical velocity from L1 and La, 1<a<2.
The actual original row is integrable AE before the norm estimate. The
measurable representative is internal and every fixed-x integral transfers
by actual AE equality in the integration variable. Near Young and the
bounded far kernel retain true finite norms, with no support or q>2 input.
Source: Definition1.1/Theorem1.2, pinned PDF3; K=x-perp/|x|^2 unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalLocalL2SmallExponent
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem bound {a : ℝ} (ha : 1<a) (ha2 : a<2)
    {ω : Plane→ℝ} (h1 : MemLp ω 1 volume) (haω : MemLp ω (ENNReal.ofReal a) volume)
    (R : ℝ) :
    let b:=2*a/(3*a-2)
    let k:Plane→Plane:=(Metric.ball (0:Plane) 1).indicator kernel
    let μ:Measure Plane:=(volume:Measure Plane).restrict (Metric.ball 0 R)
    (∀ᵐ x ∂(volume:Measure Plane), Integrable (fun y:Plane=>ω y • kernel (x-y)) volume) ∧
    MemLp k (ENNReal.ofReal b) volume ∧ MemLp (canonicalVelocity ω) 2 μ ∧
    eLpNorm (canonicalVelocity ω) 2 μ ≤
      eLpNorm k (ENNReal.ofReal b) volume * eLpNorm ω (ENNReal.ofReal a) volume +
        eLpNorm ω 1 volume * (volume (Metric.ball (0:Plane) R))^(1/2:ℝ) ∧
    (eLpNorm (canonicalVelocity ω) 2 μ).toReal ≤
      (eLpNorm k (ENNReal.ofReal b) volume).toReal * (eLpNorm ω (ENNReal.ofReal a) volume).toReal +
        (eLpNorm ω 1 volume).toReal * (volume (Metric.ball (0:Plane) R)).toReal^(1/2:ℝ) := by
  dsimp only
  have hRows:=CanonicalAEIntegrability.integrable_rows h1
  let b:=2*a/(3*a-2)
  let k:Plane→Plane:=(Metric.ball (0:Plane) 1).indicator kernel
  let μ:Measure Plane:=(volume:Measure Plane).restrict (Metric.ball 0 R)
  have ha0:0<a:=lt_trans zero_lt_one ha
  have hden:0<3*a-2:=by linarith
  have hb0:0<b:=div_pos (mul_pos (by norm_num) ha0) hden
  have hb1:1<b:=(lt_div_iff₀ hden).mpr (by linarith)
  have hb2:b<2:=(div_lt_iff₀ hden).mpr (by linarith)
  have hRel:1/b+1/a=1+1/(2:ℝ):=by
    dsimp only [b]
    field_simp [ha0.ne',hden.ne']; ring
  have hk:MemLp k (ENNReal.ofReal b) volume:=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr
      (memLp_kernel_ball_of_lt_two hb0 hb2 1)
  have hkm:Measurable k:=measurable_kernel.indicator Metric.isOpen_ball.measurableSet
  let ω0:=h1.aestronglyMeasurable.mk ω
  have hω0m:Measurable ω0:=h1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hEq:ω =ᵐ[volume] ω0:=h1.aestronglyMeasurable.ae_eq_mk
  have hRowEq (x:Plane) : (fun y:Plane=>ω y • kernel (x-y)) =ᵐ[volume]
      (fun y:Plane=>ω0 y • kernel (x-y)):=by
    filter_upwards [hEq] with y hy
    rw [hy]
  have hRows0 : ∀ᵐ x ∂(volume:Measure Plane), Integrable (fun y:Plane=>ω0 y • kernel (x-y)) volume:=
    hRows.mono (fun x hx=>hx.congr (hRowEq x))
  have hCan (x:Plane):canonicalVelocity ω x=canonicalVelocity ω0 x:=integral_congr_ae (hRowEq x)
  let M:=eLpNorm ω 1 volume
  let F:Plane→ℝ≥0∞:=fun x=>∫⁻ y:Plane, ‖k (x-y)‖ₑ*‖ω0 y‖ₑ
  have hJoint:Measurable (fun z:Plane×Plane=>‖k (z.1-z.2)‖ₑ*‖ω0 z.2‖ₑ):=by fun_prop
  have hFm:Measurable F:=hJoint.lintegral_prod_right
  have hYoung:eLpNorm F 2 volume≤eLpNorm k (ENNReal.ofReal b) volume*eLpNorm ω (ENNReal.ofReal a) volume:=by
    have hY:=FiniteENNRealYoungConvolution.eLpNorm_lintegral_convolution_le
      (volume:Measure Plane) hb0 ha0 hb2.le ha2.le hRel hkm.enorm hω0m.enorm
    simpa only [F,ENNReal.ofReal_ofNat,eLpNorm_enorm,←eLpNorm_congr_ae hEq] using hY
  have hK (z:Plane):‖kernel z‖ₑ≤‖k z‖ₑ+1:=by
    by_cases hz:z∈Metric.ball (0:Plane) 1
    · simp only [k,indicator_of_mem hz]
      exact le_self_add
    · simp only [k,indicator_of_notMem hz,enorm_zero,zero_add]
      have hh:‖kernel z‖≤1:=norm_kernel_le_one_of_one_le
        (le_of_not_gt (fun hn=>hz (by simpa only [Metric.mem_ball,dist_zero_right] using hn)))
      simpa only [←ofReal_norm,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
  have hPoint : ∀ᵐ x ∂(volume:Measure Plane), ‖canonicalVelocity ω x‖ₑ≤F x+M:=by
    filter_upwards [hRows0] with x hx
    rw [hCan]
    calc
      _≤∫⁻ y:Plane, ‖ω0 y • kernel (x-y)‖ₑ:=
        enorm_integral_le_lintegral_enorm (fun y:Plane=>ω0 y • kernel (x-y))
      _=(∫⁻ y:Plane, ‖kernel (x-y)‖ₑ*‖ω0 y‖ₑ):=by simp_rw [enorm_smul]; congr 1; funext y; exact mul_comm _ _
      _≤∫⁻ y:Plane, (‖k (x-y)‖ₑ+1)*‖ω0 y‖ₑ:=lintegral_mono fun y=>mul_le_mul' (hK (x-y)) le_rfl
      _=F x+M:=by
        simp_rw [add_mul,one_mul]
        rw [lintegral_add_left (by fun_prop)]
        rw [←eLpNorm_one_eq_lintegral_enorm]
        change F x+eLpNorm ω0 1 volume=F x+eLpNorm ω 1 volume
        rw [←eLpNorm_congr_ae hEq]
  have hBound:eLpNorm (canonicalVelocity ω) 2 μ≤
      eLpNorm k (ENNReal.ofReal b) volume*eLpNorm ω (ENNReal.ofReal a) volume+
        M*(volume (Metric.ball (0:Plane) R))^(1/2:ℝ):=by
    calc
      _≤eLpNorm (fun x:Plane=>F x+M) 2 μ:=by
        apply eLpNorm_mono_enorm_ae
        simpa only [enorm_eq_self] using
          (ae_restrict_of_ae hPoint : ∀ᵐ x ∂μ, ‖canonicalVelocity ω x‖ₑ≤F x+M)
      _≤eLpNorm F 2 μ+eLpNorm (fun _:Plane=>M) 2 μ:=
        eLpNorm_add_le hFm.aestronglyMeasurable.restrict aestronglyMeasurable_const (by norm_num)
      _≤eLpNorm F 2 volume+M*(volume (Metric.ball (0:Plane) R))^(1/2:ℝ):=by
        apply add_le_add (eLpNorm_restrict_le F 2 volume _) (le_of_eq _)
        simp only [eLpNorm_const' M (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤),
          enorm_eq_self,ENNReal.toReal_ofNat,μ,Measure.restrict_apply_univ]
      _≤_:=add_le_add hYoung le_rfl
  have hFinite:eLpNorm k (ENNReal.ofReal b) volume*eLpNorm ω (ENNReal.ofReal a) volume+
      M*(volume (Metric.ball (0:Plane) R))^(1/2:ℝ)<⊤:=by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hk.eLpNorm_lt_top haω.eLpNorm_lt_top,
      ENNReal.mul_lt_top h1.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_ne_top)⟩
  have hu:MemLp (canonicalVelocity ω) 2 μ:=
    ⟨(aestronglyMeasurable_canonicalVelocity h1.aestronglyMeasurable).restrict,hBound.trans_lt hFinite⟩
  refine ⟨hRows,hk,hu,hBound,?_⟩
  have hB1 : eLpNorm k (ENNReal.ofReal b) volume*eLpNorm ω (ENNReal.ofReal a) volume≠⊤:=
    ENNReal.mul_ne_top hk.eLpNorm_ne_top haω.eLpNorm_ne_top
  have hB2 : M*(volume (Metric.ball (0:Plane) R))^(1/2:ℝ)≠⊤:=
    ENNReal.mul_ne_top h1.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ)≤1/2) measure_ball_ne_top)
  have hReal:=ENNReal.toReal_mono hFinite.ne hBound
  rw [ENNReal.toReal_add hB1 hB2,ENNReal.toReal_mul,ENNReal.toReal_mul,←ENNReal.toReal_rpow] at hReal
  simpa only [M] using hReal

end EulerLean.Euler.CanonicalLocalL2SmallExponent
