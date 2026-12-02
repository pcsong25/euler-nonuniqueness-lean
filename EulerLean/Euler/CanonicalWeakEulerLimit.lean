import EulerLean.Euler.TestedEulerLimit
import EulerLean.Euler.CanonicalWeakVelocityIdentification
/-!
# One actual common canonical weak Euler limit

Source PDF65, assembling the already proved unforced weak Euler limit and
canonical identification. The construction is invoked ONCE. The SAME actual
pressures, joint velocity representatives, weak vorticity/pressure classes,
strong closed-time velocity paths and strict index map are retained before
ALL countable branches, real observation balls and weak pairing tests.

The added canonical identity is AE in time and space, using the original
weak vorticity class. No canonical/PDE identity, new subsequence or new
representative is supplied. Strong transported vorticity, every-time
canonicality, limiting inverse identities and the full source Lemma6.3
remain separate. This is not Definition1.1 or a nonunique pair.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakEulerLimit
open Set Filter MeasureTheory WeakEquation BoundedEulerTimeAverages
open scoped ENNReal Topology

theorem exists_common_canonical_weakEuler {B : Type*} [Countable B] {q M R : ℝ} (hq : 3 ≤ q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a ∉ Metric.closedBall (0 : Plane) R → w₀ b n a = 0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal +
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal ≤ M) :
    ∃ P : B → ℕ → ℝ → Plane → ℝ,
      ∃ hP : ∀ b n, JointPoissonPressure (BoundedEulerFlow.field (w₀ b n) R (X b n)) (P b n),
        (∀ b n t, t ∈ Icc (0 : ℝ) 1 → MemLp (P b n t) 3 volume ∧
          (eLpNorm (P b n t) 3 volume).toReal ≤ BoundedEulerPressureBounds.uniformBound q M R) ∧
        ∃ u : B → ℝ → Plane → Plane, (∀ b, StronglyMeasurable (Function.uncurry (u b))) ∧
          ∃ hS : ∀ b, StrongLocalL2Path (u b),
            ∃ w Q : B → Lp ℝ 2 spacetimeVolume, ∃ σ : ℕ → ℕ, StrictMono σ ∧
              (∀ b, ‖w b‖ ≤ SpacetimeVorticityL2.bound q M R ∧
                ‖Q b‖ ≤ SpacetimePressureL2.bound q M R) ∧
              (∀ b (r : ℝ) (hr : 0 < r), TendstoUniformly
                (fun n t => CanonicalLocalTimeCompactness.fieldClass
                  (h1 b (σ n)) (hTop b (σ n)) (hs b (σ n)) (hX b (σ n)) r hr t)
                (fun t : CanonicalLocalTimeCompactness.Time => ((hS b r hr).memLp t t.2).toLp (u b t)) atTop) ∧
              (∀ b (f : Lp ℝ 2 spacetimeVolume), Tendsto
                (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 b (σ n)) (hTop b (σ n))
                  (hs b (σ n)) (hX b (σ n))) f) atTop (𝓝 (inner ℝ (w b) f))) ∧
              (∀ b (f : Lp ℝ 2 spacetimeVolume), Tendsto
                (fun n => inner ℝ (SpacetimePressureL2.pressureClass (hP b (σ n))) f)
                atTop (𝓝 (inner ℝ (Q b) f))) ∧
              (∀ b, IsWeakEuler (u b) (Function.curry (Q b))) ∧
              ∀ b, ∀ᵐ t ∂BoundedEulerTimeAverages.timeMeasure,
                u b t =ᵐ[volume] canonicalVelocity (fun y => w b (t,y)) := by
  obtain ⟨P,hP,hPthree,u,hum,hS,w,Q,σ,hσ,hB,hconv,hw,hQ,he⟩ :=
    TestedEulerLimit.exists_common_weakEuler hq w₀ h1 hTop hs X hX hM
  refine ⟨P,hP,hPthree,u,hum,hS,w,Q,σ,hσ,hB,hconv,hw,hQ,he,?_⟩
  intro b
  exact CanonicalWeakVelocityIdentification.canonical_ae hq
    (fun n => h1 b (σ n)) (fun n => hTop b (σ n)) (fun n => hs b (σ n))
    (fun n => hX b (σ n)) (fun n => hM b (σ n)) (hS b) (hum b) (hconv b) (hw b)

end EulerLean.Euler.CanonicalWeakEulerLimit
