import EulerLean.Euler.CanonicalWeakVorticityCompactness
import EulerLean.Euler.SpacetimePressureL2

/-!
# One actual common subsequence for velocity, vorticity and pressure

Source PDF65, simultaneous compactness in Lemma6.3. Each finite Euler field
constructs ONE genuine joint Poisson pressure, retaining its every-time
Poisson conditions and uniform L3 bound. The actual common spacetime-L2
pressure bound yields primary simultaneous weak Hilbert extraction for
all countable branches. Composition of strict index maps preserves the
SAME strong local velocity paths and all actual weak vorticity pairings.

The final subsequence precedes ALL branches, radii and Hilbert tests.
Neither pressure existence/bounds, weak limits, convergence nor PDE-limit
identities are inputs. The pressure and vorticity limits are actual L2
classes on the manuscript's physical spacetime slab. Canonical/curl
identification, time-uniform limiting Lq bounds and passage of the Euler
momentum equation remain separate obligations. No full Lemma6.3 claim.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakPressureCompactness
open Set Filter MeasureTheory CanonicalLocalTimeCompactness BoundedEulerTimeAverages
open scoped ENNReal Topology

theorem exists_common_subsequence {B : Type*} [Countable B] {q M R : ℝ} (hq : 3≤q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a∉Metric.closedBall (0:Plane) R → w₀ b n a=0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal+
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal≤M) :
    ∃ P : B → ℕ → ℝ → Plane → ℝ,
      ∃ hP : ∀ b n, JointPoissonPressure (BoundedEulerFlow.field (w₀ b n) R (X b n)) (P b n),
        (∀ b n t, t∈Icc (0:ℝ) 1 → MemLp (P b n t) 3 volume ∧
          (eLpNorm (P b n t) 3 volume).toReal≤BoundedEulerPressureBounds.uniformBound q M R) ∧
        ∃ u : B → ℝ → Plane → Plane, (∀ b, StronglyMeasurable (Function.uncurry (u b))) ∧
          ∃ hS : ∀ b, StrongLocalL2Path (u b),
            ∃ w Q : B → Lp ℝ 2 WeakEquation.spacetimeVolume,
              ∃ φ : ℕ → ℕ, StrictMono φ ∧
                (∀ b, ‖w b‖≤SpacetimeVorticityL2.bound q M R ∧
                  ‖Q b‖≤SpacetimePressureL2.bound q M R) ∧
                (∀ b (r : ℝ) (hr : 0<r),
                  TendstoUniformly (fun n t => fieldClass (h1 b (φ n)) (hTop b (φ n)) (hs b (φ n))
                    (hX b (φ n)) r hr t)
                    (fun t : Time => ((hS b r hr).memLp t t.2).toLp (u b t)) atTop) ∧
                (∀ b (f : Lp ℝ 2 WeakEquation.spacetimeVolume),
                  Tendsto (fun n => inner ℝ
                    (SpacetimeVorticityL2.spacetimeClass (h1 b (φ n)) (hTop b (φ n))
                      (hs b (φ n)) (hX b (φ n))) f) atTop (𝓝 (inner ℝ (w b) f))) ∧
                ∀ b (f : Lp ℝ 2 WeakEquation.spacetimeVolume),
                  Tendsto (fun n => inner ℝ (SpacetimePressureL2.pressureClass (hP b (φ n))) f)
                    atTop (𝓝 (inner ℝ (Q b) f)) := by
  have he (b : B) (n : ℕ) := SpacetimePressureL2.exists_pressure_with_bounds
    (h1 b n) (hTop b n) (hs b n) (hX b n) (by linarith : 2<q) (hM b n)
  choose P hP hPB hPthree using he
  obtain ⟨u,hm,hS,w,φ,hφ,hw,hconv,hweak⟩ :=
    CanonicalWeakVorticityCompactness.exists_common_subsequence hq w₀ h1 hTop hs X hX hM
  let a (n : ℕ) (b : B) : Lp ℝ 2 WeakEquation.spacetimeVolume :=
    SpacetimePressureL2.pressureClass (hP b (φ n))
  have ha (n : ℕ) (b : B) : ‖a n b‖≤SpacetimePressureL2.bound q M R := hPB b (φ n)
  have : SFinite WeakEquation.spacetimeVolume := by
    unfold WeakEquation.spacetimeVolume
    infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨Q,ψ,hψ,hQ,hQweak⟩ := CommonHilbertWeakSequence.exists_common_subsequence ha
  refine ⟨P,hP,hPthree,u,hm,hS,w,Q,φ ∘ ψ,hφ.comp hψ,fun b => ⟨hw b,hQ b⟩,?_,?_,?_⟩
  · intro b r hr E hE
    exact hψ.tendsto_atTop.eventually (hconv b r hr E hE)
  · intro b f
    exact (hweak b f).comp hψ.tendsto_atTop
  · exact hQweak

end EulerLean.Euler.CanonicalWeakPressureCompactness
