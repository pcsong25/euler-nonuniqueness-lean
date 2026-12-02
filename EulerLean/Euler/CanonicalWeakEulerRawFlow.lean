import EulerLean.Euler.CanonicalWeakEulerLimit
import EulerLean.Euler.CanonicalWeakVorticitySlices
import EulerLean.Euler.RawCanonicalRegularFlow

/-! Actual preflow caller on ONE common canonical weak Euler extraction.
All pressure, weak-class, strong closed-time velocity and subsequence outputs
are retained literally. Initial finite norms derive M nonnegativity branchwise
before real slice conversion; no Nonempty branch type is imposed. The SAME
extracted u/w supply actual invertible RLFs before limiting transport, with
the honest speed 2*Cq*M. This does not identify w as a transported density. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalWeakEulerRawFlow
open Set Filter MeasureTheory WeakEquation BoundedEulerTimeAverages
open scoped ENNReal Topology

theorem exists_common_regularFlow {B : Type*} [Countable B] {q M R : ℝ} (hq : 3 ≤ q)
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
              (∀ b, ∀ᵐ t ∂BoundedEulerTimeAverages.timeMeasure,
                u b t =ᵐ[volume] canonicalVelocity (fun y => w b (t,y))) ∧
              ∃ F Y : B → ℝ → Plane → Plane, ∀ b,
                (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
                  (MemLp (fun x => w b (t,x)) 1 volume ∧
                    (eLpNorm (fun x => w b (t,x)) 1 volume).toReal ≤ M) ∧
                  (MemLp (fun x => w b (t,x)) (ENNReal.ofReal q) volume ∧
                    (eLpNorm (fun x => w b (t,x)) (ENNReal.ofReal q) volume).toReal ≤ M)) ∧
                Measurable (Function.uncurry (F b)) ∧ StronglyMeasurable (Function.uncurry (Y b)) ∧
                Flow.IsInvertibleRegularLagrangianFlow (u b) (F b) (Y b) ∧
                (∀ r : ℝ, StrongLpPath (Y b) 1 le_rfl (volume.restrict (Metric.ball (0 : Plane) r))) ∧
                (∀ᵐ x ∂volume, ∀ t : ℝ, ‖F b t x - x‖ ≤ 2 * canonicalVelocityBoundConstant q * M) ∧
                (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1,
                  ‖F b t x - x‖ ≤ (2 * canonicalVelocityBoundConstant q * M) * t) ∧
                ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume,
                  ‖Y b t x - x‖ ≤ (2 * canonicalVelocityBoundConstant q * M) * t := by
  have hInitQ (b : B) (n : ℕ) : MemLp (w₀ b n) (ENNReal.ofReal q) volume :=
    BoundedEulerTransport.initial_memLp (hTop b n) (hs b n) (ENNReal.ofReal q)
  have hMnonneg (b : B) : 0 ≤ M := by
    calc
      0 ≤ (eLpNorm (w₀ b 0) 1 volume +
        eLpNorm (w₀ b 0) (ENNReal.ofReal q) volume).toReal := ENNReal.toReal_nonneg
      _ = (eLpNorm (w₀ b 0) 1 volume).toReal +
        (eLpNorm (w₀ b 0) (ENNReal.ofReal q) volume).toReal :=
          ENNReal.toReal_add (h1 b 0).eLpNorm_ne_top (hInitQ b 0).eLpNorm_ne_top
      _ ≤ M := hM b 0
  obtain ⟨P, hP, hPthree, u, hum, hS, w, Q, σ, hσ, hB, hconv, hw, hQ, he, hCanonical⟩ :=
    CanonicalWeakEulerLimit.exists_common_canonical_weakEuler hq w₀ h1 hTop hs X hX hM
  have hSlices (b : B) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      (MemLp (fun x => w b (t,x)) 1 volume ∧
        (eLpNorm (fun x => w b (t,x)) 1 volume).toReal ≤ M) ∧
      (MemLp (fun x => w b (t,x)) (ENNReal.ofReal q) volume ∧
        (eLpNorm (fun x => w b (t,x)) (ENNReal.ofReal q) volume).toReal ≤ M) := by
    have hRaw := CanonicalWeakVorticitySlices.limit_l1_lq_slices
      (fun n => w₀ b (σ n)) (fun n => h1 b (σ n)) (fun n => hTop b (σ n))
      (fun n => hs b (σ n)) (fun n => X b (σ n)) (fun n => hX b (σ n))
      hq (fun n => hM b (σ n)) (hw b)
    simp only [BoundedEulerTimeAverages.timeMeasure, restrict_Ioo_eq_restrict_Icc] at hRaw
    filter_upwards [hRaw] with t ht
    refine ⟨⟨ht.1.1, ?_⟩, ⟨ht.2.1, ?_⟩⟩
    · simpa only [ENNReal.toReal_ofReal (hMnonneg b)] using
        (ENNReal.toReal_le_toReal ht.1.1.eLpNorm_ne_top ENNReal.ofReal_ne_top).2 ht.1.2
    · simpa only [ENNReal.toReal_ofReal (hMnonneg b)] using
        (ENNReal.toReal_le_toReal ht.2.1.eLpNorm_ne_top ENNReal.ofReal_ne_top).2 ht.2.2
  have hCanonicalClosed (b : B) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      u b t =ᵐ[volume] canonicalVelocity (fun x => w b (t,x)) := by
    simpa only [BoundedEulerTimeAverages.timeMeasure, restrict_Ioo_eq_restrict_Icc] using hCanonical b
  have hFlow (b : B) := RawCanonicalRegularFlow.exists_regularFlow
    (w := w b) hq (hum b) (hSlices b) (hCanonicalClosed b)
  choose F Y hFlowData using hFlow
  refine ⟨P, hP, hPthree, u, hum, hS, w, Q, σ, hσ, hB, hconv, hw, hQ, he, hCanonical, F, Y, ?_⟩
  intro b
  exact ⟨hSlices b, hFlowData b⟩

end EulerLean.Euler.CanonicalWeakEulerRawFlow
