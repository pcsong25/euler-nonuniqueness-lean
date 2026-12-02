import EulerLean.Euler.IntervalFlow

/-!
# Genuine restart of an original-interval regular Lagrangian flow

Source: the finite-interval restart in (3.11). The actual restarted maps
are X(t0+s,Y(t0,a)) and X(t0,Y(t0+s,x)). Their MP and AE inverse
identities are derived from the original maps. The original common conull
trajectory set pulls back through the MP inverse at t0; actual time
translation preserves absolute continuity and null exceptional time sets.
The shifted velocity has NO time factor.

The initial restarted density is the original density at t0. Exact
transport is retained at every closed physical time with its own spatial
null set. No continuity, speed bound, Euler equation or path oracle is
added. Both the start time and the restarted interval may be zero.
-/

noncomputable section
namespace EulerLean.Flow.RestartedIntervalFlow

open Set Filter MeasureTheory
open scoped Topology

def velocity (t₀ : ℝ) (u : ℝ → ℂ → ℂ) (s : ℝ) (x : ℂ) : ℂ := u (t₀ + s) x

def forward (t₀ : ℝ) (X Y : ℝ → ℂ → ℂ) (s : ℝ) (a : ℂ) : ℂ := X (t₀ + s) (Y t₀ a)

def inverse (t₀ : ℝ) (X Y : ℝ → ℂ → ℂ) (s : ℝ) (x : ℂ) : ℂ := X t₀ (Y (t₀ + s) x)

def density (t₀ : ℝ) (ν : ℝ → ℂ → ℝ) (s : ℝ) (x : ℂ) : ℝ := ν (t₀ + s) x

/-- Translation of the actual epsilon-delta AC condition, including
zero-length intervals and with no differentiability hypothesis. -/
theorem absolutelyContinuous_precomp_add {F : Type*} [PseudoMetricSpace F]
    {f : ℝ → F} {a b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f (c + a) (c + b)) :
    AbsolutelyContinuousOnInterval (fun s => f (c + s)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro B hB hlen
  let e := OrderIso.addLeft c
  let C : ℕ × (ℕ → ℝ × ℝ) := ⟨B.1, fun i => (e (B.2 i).1, e (B.2 i).2)⟩
  have hC : C ∈ AbsolutelyContinuousOnInterval.disjWithin (c + a) (c + b) := by
    constructor
    · intro i hi
      exact ⟨e.monotone.image_uIcc_subset ⟨_, (hB.1 i hi).1, rfl⟩,
        e.monotone.image_uIcc_subset ⟨_, (hB.1 i hi).2, rfl⟩⟩
    · intro i hi j hj hij
      apply Disjoint.of_preimage e.surjective
      change Disjoint (e.toOrderEmbedding ⁻¹' uIoc (e.toOrderEmbedding (B.2 i).1) (e.toOrderEmbedding (B.2 i).2))
        (e.toOrderEmbedding ⁻¹' uIoc (e.toOrderEmbedding (B.2 j).1) (e.toOrderEmbedding (B.2 j).2))
      rw [OrderEmbedding.preimage_uIoc, OrderEmbedding.preimage_uIoc]
      exact hB.2 hi hj hij
  have hdist (x y : ℝ) : dist (e x) (e y) = dist x y := by
    change dist (c + x) (c + y) = dist x y
    simp only [Real.dist_eq, add_sub_add_left_eq_sub]
  exact hbound C hC (by simpa only [C, hdist] using hlen)

theorem ae_time_shift {T t₀ S : ℝ} (ht₀ : 0 ≤ t₀) (hEnd : t₀ + S ≤ T)
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), P t) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), P (t₀ + s) := by
  have hg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 T → P t :=
    (ae_restrict_iff' measurableSet_Ioo).mp hP
  have hp := (measurePreserving_add_left (volume : Measure ℝ) t₀).quasiMeasurePreserving.ae hg
  filter_upwards [hp.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with s hs hst
  exact hs ⟨by linarith only [ht₀, hst.1], by linarith only [hEnd, hst.2]⟩

/-- Composition of the two actual inverse pairs gives the true map
from one physical time to the other and its reverse map. -/
theorem between_inverse {X₀ Y₀ X₁ Y₁ : ℂ → ℂ}
    (h₀ : IsAEMeasurePreservingInverse X₀ Y₀) (h₁ : IsAEMeasurePreservingInverse X₁ Y₁) :
    IsAEMeasurePreservingInverse (X₁ ∘ Y₀) (X₀ ∘ Y₁) := by
  refine ⟨h₁.measurePreserving.comp h₀.inverse_measurePreserving,
    h₀.measurePreserving.measurable.comp h₁.measurable_inverse, ?_, ?_⟩
  · filter_upwards [h₀.inverse_measurePreserving.quasiMeasurePreserving.ae h₁.left_inverse_ae,
      h₀.right_inverse_ae] with x hx hbase
    change X₀ (Y₁ (X₁ (Y₀ x))) = x
    rw [hx, hbase]
  · filter_upwards [h₁.inverse_measurePreserving.quasiMeasurePreserving.ae h₀.left_inverse_ae,
      h₁.right_inverse_ae] with x hx hbase
    change X₁ (Y₀ (X₀ (Y₁ x))) = x
    rw [hx, hbase]

theorem regularFlow {T t₀ S : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S) (hEnd : t₀ + S ≤ T) :
    IsInvertibleRegularLagrangianFlowOn S (velocity t₀ u) (forward t₀ X Y) (inverse t₀ X Y) := by
  have ht₀T : t₀ ∈ Icc (0 : ℝ) T := ⟨ht₀, by linarith only [hS, hEnd]⟩
  have hT : 0 ≤ T := ht₀.trans ht₀T.2
  have h₀ := hflow.inverse_at t₀ ht₀T
  have htime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : t₀ + s ∈ Icc (0 : ℝ) T :=
    ⟨add_nonneg ht₀ hs.1, by linarith only [hs.2, hEnd]⟩
  refine ⟨?_, ?_, ?_⟩
  · let τ : Icc (0 : ℝ) S → Icc (0 : ℝ) T := fun s => ⟨t₀ + s, htime s s.property⟩
    have hτ : Continuous τ := by fun_prop
    have hp : Measurable (fun p : Icc (0 : ℝ) S × ℂ => (τ p.1, Y t₀ p.2)) :=
      (hτ.measurable.comp measurable_fst).prodMk (h₀.measurable_inverse.comp measurable_snd)
    exact hflow.measurable.comp hp
  · intro s hs
    exact between_inverse h₀ (hflow.inverse_at (t₀ + s) (htime s hs))
  · filter_upwards [h₀.inverse_measurePreserving.quasiMeasurePreserving.ae hflow.trajectories,
      h₀.right_inverse_ae] with a ha hinit
    have hAC : AbsolutelyContinuousOnInterval (fun t => X t (Y t₀ a)) t₀ (t₀ + S) :=
      ha.1.mono (by
        rw [uIcc_of_le (le_add_of_nonneg_right hS), uIcc_of_le hT]
        exact Icc_subset_Icc ht₀ hEnd)
    refine ⟨?_, ?_, ?_⟩
    · change AbsolutelyContinuousOnInterval (fun s => X (t₀ + s) (Y t₀ a)) 0 S
      exact absolutelyContinuous_precomp_add
        (f := fun r => X r (Y t₀ a)) (a := 0) (b := S) (c := t₀)
        (by simpa only [add_zero] using hAC)
    · simpa only [forward, add_zero] using hinit
    · change ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
        HasDerivAt (fun q => X (t₀ + q) (Y t₀ a)) (u (t₀ + s) (X (t₀ + s) (Y t₀ a))) s
      have hshift := ae_time_shift (P := fun r => HasDerivAt (fun q => X q (Y t₀ a))
        (u r (X r (Y t₀ a))) r) ht₀ hEnd ha.2.2
      filter_upwards [hshift] with s hs
      convert! hs.scomp s ((hasDerivAt_id s).const_add t₀) using 1
      simp only [one_smul]

theorem exactTransport {T t₀ S : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : IsInvertibleRegularLagrangianFlowOn T u X Y)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S) (hEnd : t₀ + S ≤ T)
    {ν : ℝ → ℂ → ℝ} {ν₀ : ℂ → ℝ} (htransport : ExactTransportOn T ν ν₀ X) :
    ExactTransportOn S (density t₀ ν) (ν t₀) (forward t₀ X Y) := by
  have ht₀T : t₀ ∈ Icc (0 : ℝ) T := ⟨ht₀, by linarith only [hS, hEnd]⟩
  have h₀ := hflow.inverse_at t₀ ht₀T
  have hbase := (h₀.transport_iff (ν t₀) ν₀).mp (htransport t₀ ht₀T)
  intro s hs
  have hst : t₀ + s ∈ Icc (0 : ℝ) T :=
    ⟨add_nonneg ht₀ hs.1, by linarith only [hs.2, hEnd]⟩
  filter_upwards [h₀.inverse_measurePreserving.quasiMeasurePreserving.ae (htransport (t₀ + s) hst),
    hbase] with a ha hb
  exact ha.trans hb.symm

end EulerLean.Flow.RestartedIntervalFlow
