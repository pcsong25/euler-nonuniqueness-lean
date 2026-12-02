import EulerLean.Euler.RepresentedClosedTimeLimit
import EulerLean.Euler.SpacetimeVorticityL2
import EulerLean.Foundation.CommonHilbertWeakSequence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Actual common strong velocity and weak spacetime vorticity extraction

Source PDF65, part of Lemma6.3. Actual finite Euler construction data give
one common velocity subsequence with the exact strong local-L2 path and
uniform-in-time convergence on every observation ball. Genuine original
spacetime vorticity classes have a common L2 bound from MP norm conservation
and finite initial support. PRIMARY separability of the actual restricted
spacetime L2 space discharges the Hilbert compactness hypotheses.

One further strict subsequence is chosen BEFORE every countable branch and
all Hilbert pairings. Composing the strict maps preserves the SAME strong
velocity limit and every original real observation radius. No weak limit,
pressure, PDE-limit certificate or common infinity bound is supplied.

This constructs actual weak L2 vorticity limits only. Identifying these as
the curl/canonical data of the velocity, recovering time-uniform Lq bounds,
constructing weak pressure limits and passing Euler remain open. It does
not claim the full source lemma or an unbounded-data Lagrangian evolution.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakVorticityCompactness
open Set Filter MeasureTheory CanonicalLocalTimeCompactness
open scoped ENNReal Topology

theorem exists_common_subsequence {B : Type*} [Countable B] {q M R : ℝ} (hq : 3≤q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a∉Metric.closedBall (0:Plane) R → w₀ b n a=0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal+
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal≤M) :
    ∃ u : B → ℝ → Plane → Plane, (∀ b, StronglyMeasurable (Function.uncurry (u b))) ∧
      ∃ hS : ∀ b, StrongLocalL2Path (u b),
        ∃ w : B → Lp ℝ 2 WeakEquation.spacetimeVolume, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ b, ‖w b‖≤SpacetimeVorticityL2.bound q M R) ∧
          (∀ b (r : ℝ) (hr : 0<r),
            TendstoUniformly (fun n t => fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n))
              (hX b (φ n)) r hr t)
              (fun t : Time => ((hS b r hr).memLp t t.2).toLp (u b t)) atTop) ∧
          ∀ b (f : Lp ℝ 2 WeakEquation.spacetimeVolume),
            Tendsto (fun n => inner ℝ
              (SpacetimeVorticityL2.spacetimeClass (h1 b (φ n)) (hTop b (φ n))
                (hs b (φ n)) (hX b (φ n))) f) atTop (𝓝 (inner ℝ (w b) f)) := by
  obtain ⟨u,hum,hS,φ,hφ,hconv⟩ := RepresentedClosedTimeLimit.exists_common_strong_path
    hq w₀ h1 hTop hs X hX hM
  let a (n : ℕ) (b : B) : Lp ℝ 2 WeakEquation.spacetimeVolume :=
    SpacetimeVorticityL2.spacetimeClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n)) (hX b (φ n))
  have ha (n : ℕ) (b : B) : ‖a n b‖≤SpacetimeVorticityL2.bound q M R :=
    SpacetimeVorticityL2.norm_spacetimeClass_le (h1 b (φ n)) (hTop b (φ n))
      (hs b (φ n)) (hX b (φ n)) hq (hM b (φ n))
  have : SFinite WeakEquation.spacetimeVolume := by
    unfold WeakEquation.spacetimeVolume
    infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨w,ψ,hψ,hw,hweak⟩ := CommonHilbertWeakSequence.exists_common_subsequence ha
  refine ⟨u,hum,hS,w,φ ∘ ψ,hφ.comp hψ,hw,?_,?_⟩
  · intro b r hr E hE
    exact hψ.tendsto_atTop.eventually (hconv b r hr E hE)
  · exact hweak

end EulerLean.Euler.CanonicalWeakVorticityCompactness
