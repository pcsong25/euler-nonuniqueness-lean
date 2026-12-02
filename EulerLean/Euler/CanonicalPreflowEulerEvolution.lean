import EulerLean.Euler.CanonicalWeakEulerRawFlow
import EulerLean.Euler.FiniteEulerFlowStrongTransport
import EulerLean.Euler.FiniteEulerLimitEvolution

/-! Direct evolution on the SAME canonical preflow extraction.
Original pressure/weak-class/subsequence/velocity/flow outputs are retained.
Only actual initial strong L1/Lq convergence is appended to the header.
The transported density is literally nu composed with the SAME Y; every
canonical evolution field retains the original u/curry Q/F/Y. No new flow
or subsequence is selected. This is not a nonunique pair or the exact Main. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.CanonicalPreflowEulerEvolution
open Set Filter MeasureTheory WeakEquation BoundedEulerTimeAverages Compactness
open FiniteEulerStrongTransport
open scoped ENNReal Topology

theorem exists_common_evolution {B : Type*} [Countable B] {q M R : ℝ} (hq : 3 ≤ q)
    (w₀ : B → ℕ → Plane → ℝ) (h1 : ∀ b n, MemLp (w₀ b n) 1 volume)
    (hTop : ∀ b n, MemLp (w₀ b n) ⊤ volume)
    (hs : ∀ b n a, a ∉ Metric.closedBall (0 : Plane) R → w₀ b n a = 0)
    (X : B → ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane))
    (hX : ∀ b n k, RegularizedEuler.Conclusion (w₀ b n) (h1 b n) k R (X b n k))
    (hM : ∀ b n, (eLpNorm (w₀ b n) 1 volume).toReal +
      (eLpNorm (w₀ b n) (ENNReal.ofReal q) volume).toReal ≤ M)
    (ν : B → Plane → ℝ)
    (hInit1 : ∀ b, InitialLpConvergence (w₀ b) (ν b) 1 le_rfl)
    (hInitq : ∀ b, InitialLpConvergence (w₀ b) (ν b) (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_of_three_le hq))) :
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
              ∃ F Y : B → ℝ → Plane → Plane, (∀ b,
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
                  ‖Y b t x - x‖ ≤ (2 * canonicalVelocityBoundConstant q * M) * t ) ∧
              ∃ e : ∀ b, LagrangianEulerEvolution q (one_lt_of_three_le hq) (ν b), ∀ b,
                UniformLocalInverseConvergence
                  (fun n => BoundedEulerFlow.inverse (w₀ b (σ n)) R (X b (σ n))) (Y b) ∧
                UniformStrongLpConvergence
                  (fun n => BoundedEulerTransport.vorticity (w₀ b (σ n)) R (X b (σ n)))
                  (fun t => ν b ∘ Y b t) 1 le_rfl volume ∧
                UniformStrongLpConvergence
                  (fun n => BoundedEulerTransport.vorticity (w₀ b (σ n)) R (X b (σ n)))
                  (fun t => ν b ∘ Y b t) (ENNReal.ofReal q)
                  (one_le_ofReal_of_one_lt (one_lt_of_three_le hq)) volume ∧
                ∃ hΩ : MemLp (fun p : ℝ × Plane => ν b (Y b p.1 p.2)) 2 spacetimeVolume,
                  w b = hΩ.toLp (fun p : ℝ × Plane => ν b (Y b p.1 p.2)) ∧
                  (w b : ℝ × Plane → ℝ) =ᵐ[spacetimeVolume] (fun p => ν b (Y b p.1 p.2)) ∧
                  IsCanonicalVelocity (fun t => ν b ∘ Y b t) (u b) ∧
                  (e b).vorticity = (fun t => ν b ∘ Y b t) ∧
                  (e b).velocity = u b ∧ (e b).pressure = Function.curry (Q b) ∧
                  (e b).flow = F b ∧ (e b).inverseFlow = Y b ∧
                  Theorem12EvolutionConclusions (e b) := by
  obtain ⟨P, hP, hPthree, u, hum, hS, w, Q, σ, hσ, hB, hconv, hw, hQ, he,
    hCanonical, F, Y, hRaw⟩ :=
    CanonicalWeakEulerRawFlow.exists_common_regularFlow hq w₀ h1 hTop hs X hX hM
  have hFlow (b : B) := (hRaw b).2.2.2.1
  have hCanonicalClosed (b : B) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      u b t =ᵐ[volume] canonicalVelocity (fun x => w b (t,x)) := by
    simpa only [BoundedEulerTimeAverages.timeMeasure, restrict_Ioo_eq_restrict_Icc] using hCanonical b
  have hSpeed (b : B) : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u b z.1 z.2‖ ≤ 2 * BoundedEulerSupport.lqSpeed q M := by
    have hspeed := (RawCanonicalDriftBounds.speed_and_divergence
      hq (hum b) (hRaw b).1 (hCanonicalClosed b)).2.1
    simpa only [BoundedEulerSupport.lqSpeed, mul_assoc] using hspeed
  have hTransport (b : B) := FiniteEulerFlowStrongTransport.strong_transport
    hq (fun n => h1 b (σ n)) (fun n => hTop b (σ n)) (fun n => hs b (σ n))
    (fun n => hX b (σ n)) (fun n => hM b (σ n)) (hS b) (hum b) (hconv b)
    (hFlow b) (hSpeed b)
    (FiniteEulerLimitEvolution.initial_subsequence (hInit1 b) hσ)
    (FiniteEulerLimitEvolution.initial_subsequence (hInitq b) hσ)
  have hYMP (b : B) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      MeasurePreserving (Y b t) volume volume :=
    ((hFlow b).inverse_at t ht).inverse_measurePreserving
  have hWeakClass (b : B) :=
    StrongTransportWeakVorticityIdentification.weak_class_eq_inverse_composition
      hq (fun n => h1 b (σ n)) (fun n => hTop b (σ n)) (fun n => hs b (σ n))
      (fun n => hX b (σ n)) (fun n => hM b (σ n))
      (hInit1 b).limit_memLp.aestronglyMeasurable (hRaw b).2.2.1 (hYMP b)
      (hTransport b).2.1 (hTransport b).2.2 (hw b)
  choose hΩ hClassEq hClassAE using hWeakClass
  let Ω (b : B) (t : ℝ) : Plane → ℝ := ν b ∘ Y b t
  have hCanEq (b : B) := StrongTransportCanonicalIdentification.canonical_ae_every_time
    (fun n => h1 b (σ n)) (fun n => hTop b (σ n)) (fun n => hs b (σ n))
    (fun n => hX b (σ n)) (hS b) (hconv b) (by linarith : 2 < q)
    (hTransport b).2.1 (hTransport b).2.2
  have hCanon (b : B) : IsCanonicalVelocity (Ω b) (u b) := by
    intro t ht
    filter_upwards [hCanEq b t ht] with x hx
    exact ⟨integrable_vorticity_smul_kernel_of_two_lt (by linarith : 2 < q)
      ((hTransport b).2.1.limit_path.memLp t ht)
      ((hTransport b).2.2.limit_path.memLp t ht) x, hx⟩
  have hTrans (b : B) : Flow.ExactTransport (Ω b) (ν b) (F b) :=
    (Flow.exactTransport_iff_eulerian (hFlow b).inverse_at).mpr
      (fun _ _ => Eventually.of_forall fun _ => rfl)
  have hInitial (b : B) : Ω b 0 =ᵐ[volume] ν b := by
    filter_upwards [((hFlow b).inverse_at 0 ⟨le_rfl, zero_le_one⟩).left_inverse_ae,
      (hFlow b).trajectories] with x hx hxt
    have hy : Y b 0 x = x := by simpa only [hxt.2.1] using hx
    exact congrArg (ν b) hy
  let e (b : B) : LagrangianEulerEvolution q (one_lt_of_three_le hq) (ν b) :=
    {vorticity := Ω b, velocity := u b, pressure := Function.curry (Q b),
     flow := F b, inverseFlow := Y b,
     vorticity_measurable := (hΩ b).aestronglyMeasurable,
     velocity_measurable := (hum b).aestronglyMeasurable,
     vorticity_l1 := (hTransport b).2.1.limit_path,
     vorticity_lp := (hTransport b).2.2.limit_path,
     canonical := hCanon b, regularLagrangianFlow := hFlow b,
     exactTransport := hTrans b, initialVorticity := hInitial b, weakEuler := he b}
  refine ⟨P, hP, hPthree, u, hum, hS, w, Q, σ, hσ, hB, hconv, hw, hQ, he,
    hCanonical, F, Y, hRaw, e, ?_⟩
  intro b
  refine ⟨(hTransport b).1, (hTransport b).2.1, (hTransport b).2.2,
    hΩ b, hClassEq b, hClassAE b, hCanon b, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact (e b).theorem12Conclusions_of_strongLq (by linarith : 2 < q) (e b).vorticity_lp

end EulerLean.Euler.CanonicalPreflowEulerEvolution
