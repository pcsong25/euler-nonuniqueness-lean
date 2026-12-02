import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Analytic bridge for the genuine Lr Riesz extension needed in
function-pressure recovery (pinned Definition1.1). Finite nonzero Lp
simple classes lie in every Lq because their nonzero level sets have finite
measure. Thus Lp intersect L2 is dense, with no input density certificate.
This proves no Riesz/PDE/pressure extension by itself. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.LpTwoDense
open MeasureTheory Set
open scoped ENNReal

private theorem simple_memLp_other {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (f : Lp.simpleFunc E p μ) :
    MemLp ((f : Lp E p μ) : α → E) q μ := by
  have hs : MemLp (Lp.simpleFunc.toSimpleFunc f) q μ :=
    SimpleFunc.memLp_of_finite_measure_preimage q
      ((SimpleFunc.memLp_iff hp0 hptop).mp (Lp.simpleFunc.memLp f))
  exact MemLp.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun f) hs

theorem dense_memLp_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hptop : p ≠ ⊤) :
    Dense {f : Lp E p μ | MemLp (f : α → E) 2 μ} := by
  apply (Lp.simpleFunc.dense (E := E) (μ := μ) hptop).mono
  intro f hf
  exact simple_memLp_other hp0 hptop ⟨f,hf⟩

end EulerLean.LpTwoDense
