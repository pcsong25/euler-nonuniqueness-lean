import EulerLean.Euler.ClosedSlabEvolution

/-!
# Transfer of all five representatives on a closed Euler time window

The flow maps agree at every closed time, and the pressure agrees almost
everywhere in spacetime. Absolute continuity uses both endpoint values.
The trajectory derivative only needs equality on a neighborhood of each
interior time. These facts allow an actual larger history to use a local
Euler solution without assigning equations outside the common window.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.ClosedSlabWindowTransfer
open Set Filter MeasureTheory WeakEquation
open scoped Topology

private theorem ac_congr {E : Type*} [PseudoMetricSpace E] {f g : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (he : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro B hB hlen
  convert hbound B hB hlen using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he (hB.1 i hi).1, he (hB.1 i hi).2]

theorem flow {u X Y F G : ℝ → Plane → Plane} (h : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, F t = X t) (hG : ∀ t ∈ Icc (0 : ℝ) 1, G t = Y t) :
    Flow.IsInvertibleRegularLagrangianFlow u F G := by
  refine ⟨?_, ?_, ?_⟩
  · have he : (fun z : Icc (0 : ℝ) 1 × Plane => F z.1 z.2) =
        (fun z : Icc (0 : ℝ) 1 × Plane => X z.1 z.2) :=
      funext fun z => congrFun (hF z.1 z.1.2) z.2
    rw [he]
    exact h.measurable
  · intro t ht
    rw [hF t ht, hG t ht]
    exact h.inverse_at t ht
  · filter_upwards [h.trajectories] with x hx
    refine ⟨ac_congr hx.1 ?_, ?_, ?_⟩
    · rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht => (congrFun (hF t ht) x).symm
    · rw [hF 0 (by norm_num), hx.2.1]
    · filter_upwards [hx.2.2, ae_restrict_mem measurableSet_Ioo] with t hd ht
      rw [hF t (Ioo_subset_Icc_self ht)]
      apply hd.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact congrFun (hF s (Ioo_subset_Icc_self hs)) x

theorem weak_pressure {u : ℝ → Plane → Plane} {P Q : ℝ → Plane → ℝ} (h : IsWeakEuler u P)
    (he : Function.uncurry P =ᵐ[spacetimeVolume] Function.uncurry Q) : IsWeakEuler u Q := by
  refine ⟨⟨⟨h.1.locallyIntegrable.velocity, h.1.locallyIntegrable.velocity_sq,
    LocallyIntegrableOn.congr he h.1.locallyIntegrable.pressure⟩, ?_, ?_⟩, h.2⟩
  · intro φ hφ
    apply (h.1.tested_integrable φ hφ).congr
    filter_upwards [he] with z hz
    simp only [momentumDensity, show P z.1 z.2 = Q z.1 z.2 from hz]
  · intro φ hφ
    refine Eq.trans (integral_congr_ae ?_) (h.1.momentum_eq φ hφ)
    filter_upwards [he] with z hz
    simp only [momentumDensity, show P z.1 z.2 = Q z.1 z.2 from hz]

def evolution {p : ℝ} {hp : 1 < p} {f : Plane → ℝ} (e : LagrangianEulerEvolution p hp f)
    (w : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    (X Y : ℝ → Plane → Plane)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = e.vorticity t)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t = e.velocity t)
    (hP : Function.uncurry e.pressure =ᵐ[spacetimeVolume] Function.uncurry P)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, X t = e.flow t)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, Y t = e.inverseFlow t) : LagrangianEulerEvolution p hp f := by
  let d := ClosedSlabEvolution.evolution e w u hw hu
  exact { d with
    pressure := P
    flow := X
    inverseFlow := Y
    regularLagrangianFlow := flow d.regularLagrangianFlow hX hY
    exactTransport := fun t ht => by rw [hX t ht]; exact d.exactTransport t ht
    weakEuler := weak_pressure d.weakEuler hP }

end EulerLean.Euler.ClosedSlabWindowTransfer
