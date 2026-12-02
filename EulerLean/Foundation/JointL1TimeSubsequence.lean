import EulerLean.Foundation.PlaneMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine common-label time-L1 convergence from joint L1 convergence

Actual product integrability first gives both temporal section integrability
and a genuinely integrable label cost x -> integral_t ||F_n(t,x)||. True Fubini
identifies its L1 norm with the ORIGINAL joint norm integral. The resulting
actual L1-class convergence to zero, primary convergence in measure and a.e.
subsequence extraction yield ONE common label set on which temporal L1 errors
converge to zero. No section measurability/integrability or pointwise convergence
is supplied as an oracle, and no uncountable intersection over physical times
is used. All integrals here are real norm integrals, so no incomplete Banach
Bochner integral is advertised by the generic codomain scope.
-/

noncomputable section
namespace EulerLean.JointL1TimeSubsequence
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem exists_subsequence {A B E:Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] {μ:Measure A} {ν:Measure B} [SFinite μ] [SFinite ν]
    {F:ℕ→A×B→E} (hI:∀n,Integrable (F n) (μ.prod ν))
    (hzero:Tendsto (fun n↦∫p,‖F n p‖ ∂μ.prod ν) atTop (𝓝 0)) :
    ∃φ:ℕ→ℕ,StrictMono φ ∧ ∀ᵐ x ∂ν,
      Tendsto (fun n↦∫t,‖F (φ n) (t,x)‖ ∂μ) atTop (𝓝 0) := by
  let cost (n:ℕ) (x:B):ℝ:=∫t,‖F n (t,x)‖ ∂μ
  have hcost (n:ℕ):Integrable (cost n) ν := (hI n).integral_norm_prod_right
  let hm (n:ℕ):MemLp (cost n) 1 ν:=memLp_one_iff_integrable.mpr (hcost n)
  have hnorm (n:ℕ):‖(hm n).toLp (cost n)‖=∫p,‖F n p‖ ∂μ.prod ν := by
    rw [Lp.norm_toLp,eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (hcost n).aestronglyMeasurable]
    have he:(fun x↦‖cost n x‖)=cost n:=by
      funext x
      exact Real.norm_of_nonneg (integral_nonneg (fun _↦norm_nonneg _))
    rw [he]
    exact (integral_prod_symm _ (hI n).norm).symm
  have ht:Tendsto (fun n↦(hm n).toLp (cost n)) atTop (𝓝 0):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_zero_right,hnorm] using hzero
  obtain ⟨φ,hφ,hlim⟩:=(tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have heq:∀ᵐ x ∂ν,∀n,(hm n).toLp (cost n) x=cost n x:=ae_all_iff.mpr (fun n↦(hm n).coeFn_toLp)
  have hz:(0:Lp ℝ 1 ν)=ᵐ[ν](0:B→ℝ):=Lp.coeFn_zero _ _ _
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hlim,heq,hz] with x hx hxe hx0
  simpa only [hxe,hx0,Pi.zero_apply] using hx

end EulerLean.JointL1TimeSubsequence
