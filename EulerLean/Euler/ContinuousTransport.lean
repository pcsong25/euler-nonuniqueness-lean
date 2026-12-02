import EulerLean.Euler.Definition
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Actual strong finite-Lp paths under continuous measure-preserving transport

Joint continuity of the actual inverse maps supplies continuity in the
compact-open topology. Mathlib's proved continuity of Lp composition then
gives the strong path of one and the same transported representative.
No smoothness of the initial density or support assumption is required.
This is a transport consequence, not nonlinear Euler self-consistency.
-/

noncomputable section

namespace EulerLean.Euler

open Set MeasureTheory
open scoped ENNReal Topology

theorem strongLpPath_of_continuous_measurePreserving
    {E : Type*} [NormedAddCommGroup E] {F : ℝ → Plane → Plane}
    (hF : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => F p.1 p.2))
    (hMP : ∀ t ∈ Icc (0 : ℝ) 1, MeasurePreserving (F t) volume volume)
    {f₀ : Plane → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpfinite : p ≠ ⊤)
    (hf₀ : MemLp f₀ p volume) :
    StrongLpPath (fun t x => f₀ (F t x)) p hp volume := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let G : Icc (0 : ℝ) 1 → C(Plane, Plane) := fun t =>
    ⟨F t, hF.comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G hF
  refine ⟨fun t ht => hf₀.comp_measurePreserving (hMP t ht), ?_⟩
  have h := (continuous_const : Continuous (fun _ : Icc (0 : ℝ) 1 => hf₀.toLp f₀))
    |>.compMeasurePreservingLp hG (fun t => hMP t t.2) hpfinite
  exact h

/-- Apply the preceding genuine composition theorem to the inverse of an
existing regular flow. The initial Lp representative is unchanged. -/
theorem strongLpPath_inverse_transport
    {E : Type*} [NormedAddCommGroup E] {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (hY : Continuous (fun p : Icc (0 : ℝ) 1 × Plane => Y p.1 p.2))
    {f₀ : Plane → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpfinite : p ≠ ⊤)
    (hf₀ : MemLp f₀ p volume) :
    StrongLpPath (fun t x => f₀ (Y t x)) p hp volume :=
  strongLpPath_of_continuous_measurePreserving hY
    (fun t ht => (hflow.inverse_at t ht).inverse_measurePreserving) hp hpfinite hf₀

end EulerLean.Euler
