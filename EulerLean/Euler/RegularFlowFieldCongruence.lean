import EulerLean.Euler.FlowSupport
import EulerLean.Euler.CanonicalJointContinuity

/-!
# Regular flows are unchanged by genuine spacetime-null field changes

The actual measure-preserving spacetime skew map pulls a field equality
back before Fubini selects one common conull set of labels. On each such
trajectory, the same actual derivative therefore solves either field's
ODE. Per-time inverse identities and all-time absolute continuity are
preserved.

The canonical application uses actual strong L1/L3 vorticity paths and
every-time L-infinity membership to prove joint measurability of the
pointwise canonical field. Measurable modifications justify reverse
Fubini for the per-time canonical equality. No trajectory equality,
stability inequality, Euler uniqueness, or flow existence is assumed.
-/

namespace EulerLean.Flow

open MeasureTheory Measure Set
open scoped ENNReal Topology

/-- A spacetime field equality holds at a.e. time along one common conull
set of labels of the actual measure-preserving flow. -/
theorem IsInvertibleRegularLagrangianFlow.ae_eq_along_trajectories
    {u v X Y : ℝ → Plane → Plane} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    (huv : Function.uncurry u =ᵐ[WeakEquation.spacetimeVolume] Function.uncurry v) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
      u t (X t x) = v t (X t x) := by
  rw [spacetimeVolume_eq_restrictedTime_prod] at huv
  have hμ : (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hμ] at huv
  have hcoe : MeasurePreserving
      (fun p : Icc (0 : ℝ) 1 × Plane => ((p.1 : ℝ), p.2))
      ((volume : Measure (Icc (0 : ℝ) 1)).prod (volume : Measure Plane))
      (((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod (volume : Measure Plane)) := by
    have htime : MeasurePreserving ((↑) : Icc (0 : ℝ) 1 → ℝ)
        (volume : Measure (Icc (0 : ℝ) 1))
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
      measurePreserving_subtype_coe measurableSet_Icc
    exact htime.prod (MeasurePreserving.id (volume : Measure Plane))
  have hsubtype := hcoe.quasiMeasurePreserving.ae huv
  have hpull := hflow.spacetime_measurePreserving.quasiMeasurePreserving.ae hsubtype
  have hswap : ∀ᵐ p ∂((volume : Measure Plane).prod (volume : Measure (Icc (0 : ℝ) 1))),
      u p.2.1 (X p.2.1 p.1) = v p.2.1 (X p.2.1 p.1) :=
    measurePreserving_swap.quasiMeasurePreserving.ae hpull
  filter_upwards [ae_ae_of_ae_prod hswap] with x hx
  have hx' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)),
      u t (X t x) = v t (X t x) :=
    (ae_restrict_iff_subtype measurableSet_Icc).mpr hx
  exact hx'.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))

/-- The same maps are a genuine regular Lagrangian flow after an a.e.
spacetime change of the prescribed field. No trajectory change is made. -/
theorem IsInvertibleRegularLagrangianFlow.congr_velocity
    {u v X Y : ℝ → Plane → Plane} (hflow : IsInvertibleRegularLagrangianFlow u X Y)
    (huv : Function.uncurry u =ᵐ[WeakEquation.spacetimeVolume] Function.uncurry v) :
    IsInvertibleRegularLagrangianFlow v X Y := by
  refine ⟨hflow.measurable, hflow.inverse_at, ?_⟩
  filter_upwards [hflow.trajectories, hflow.ae_eq_along_trajectories huv] with x hx heq
  refine ⟨hx.1, hx.2.1, ?_⟩
  filter_upwards [hx.2.2, heq] with t ht htv
  simpa only [htv] using ht

/-- A jointly a.e. measurable pair with equal slices is equal on actual
spacetime. The reverse Fubini implication is applied only to measurable
modifications, rather than an arbitrary null-set predicate. -/
theorem ae_spacetime_eq_of_ae_slices {u v : ℝ → Plane → Plane}
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    (hv : AEStronglyMeasurable (Function.uncurry v) WeakEquation.spacetimeVolume)
    (huv : ∀ t ∈ Icc (0 : ℝ) 1, u t =ᵐ[volume] v t) :
    Function.uncurry u =ᵐ[WeakEquation.spacetimeVolume] Function.uncurry v := by
  rw [spacetimeVolume_eq_restrictedTime_prod] at hu hv ⊢
  have hmk : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)),
      ∀ᵐ x ∂(volume : Measure Plane),
        hu.mk (Function.uncurry u) (t, x) = hv.mk (Function.uncurry v) (t, x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_ae_of_ae_prod hu.ae_eq_mk, ae_ae_of_ae_prod hv.ae_eq_mk] with t ht hut hvt
    filter_upwards [hut, hvt, huv t (Ioo_subset_Icc_self ht)] with x hux hvx heq
    exact hux.symm.trans (heq.trans hvx)
  have hmkprod : hu.mk (Function.uncurry u) =ᵐ[
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure Plane)]
      hv.mk (Function.uncurry v) :=
    (ae_prod_iff_ae_ae (measurableSet_eq_fun
      hu.stronglyMeasurable_mk.measurable hv.stronglyMeasurable_mk.measurable)).mpr hmk
  exact hu.ae_eq_mk.trans (hmkprod.trans hv.ae_eq_mk.symm)

end EulerLean.Flow

namespace EulerLean.Euler

open MeasureTheory Set
open scoped ENNReal Topology

/-- Genuine canonical path regularity makes its pointwise field jointly
a.e. measurable on the physical slab, including its singular convolution. -/
theorem aestronglyMeasurable_canonicalVelocity_spacetime
    {ω : ℝ → Plane → ℝ} (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume) :
    AEStronglyMeasurable (fun p : ℝ × Plane => canonicalVelocity (ω p.1) p.2)
      WeakEquation.spacetimeVolume := by
  have hc := (continuousOn_canonicalVelocity_spacetime h1 h3 hTop).mono
    (prod_mono Ioo_subset_Icc_self subset_rfl)
  exact hc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)

/-- The per-time canonical predicate gives actual spacetime equality once
the chosen representative and the proved continuous canonical field are
jointly a.e. measurable. No common spatial exceptional set is assumed. -/
theorem ae_eq_canonicalVelocity_spacetime
    {ω : ℝ → Plane → ℝ} {u : ℝ → Plane → Plane}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    (hcanonical : IsCanonicalVelocity ω u) :
    Function.uncurry u =ᵐ[WeakEquation.spacetimeVolume]
      (fun p : ℝ × Plane => canonicalVelocity (ω p.1) p.2) := by
  apply Flow.ae_spacetime_eq_of_ae_slices (v := fun t => canonicalVelocity (ω t)) hu
    (aestronglyMeasurable_canonicalVelocity_spacetime h1 h3 hTop)
  intro t ht
  filter_upwards [hcanonical t ht] with x hx
  exact hx.2

/-- A flow of an arbitrary canonical representative is a flow of the
actual pointwise canonical convolution, on the same common conull labels. -/
theorem canonical_regularLagrangianFlow_of_isCanonicalVelocity
    {ω : ℝ → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (h3 : StrongLpPath ω 3 (by norm_num) volume)
    (hTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    (hcanonical : IsCanonicalVelocity ω u) :
    Flow.IsInvertibleRegularLagrangianFlow (fun t => canonicalVelocity (ω t)) X Y :=
  hflow.congr_velocity (ae_eq_canonicalVelocity_spacetime h1 h3 hTop hu hcanonical)

namespace LagrangianEulerEvolution

/-- For any actual evolution with bounded initial vorticity, exact
transport derives every-time boundedness. The additional strong L3 path
is explicit here and can be supplied by a separate interpolation theorem. -/
theorem velocity_ae_eq_canonicalVelocity {p : ℝ} {hp : 1 < p} {ω₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution p hp ω₀)
    (h3 : StrongLpPath e.vorticity 3 (by norm_num) volume)
    (hTop₀ : MemLp ω₀ ⊤ volume) :
    Function.uncurry e.velocity =ᵐ[WeakEquation.spacetimeVolume]
      (fun z : ℝ × Plane => canonicalVelocity (e.vorticity z.1) z.2) := by
  apply ae_eq_canonicalVelocity_spacetime e.vorticity_l1 h3 _
    e.velocity_measurable e.canonical
  intro t ht
  exact (Invariants.memLp_iff_at_every_time e.regularLagrangianFlow
    e.exactTransport ⊤ t ht).mpr hTop₀

/-- An arbitrary evolution's actual maps solve the pointwise canonical
ODE after the proved null-field transfer, not a separately chosen flow. -/
theorem canonical_regularLagrangianFlow {p : ℝ} {hp : 1 < p} {ω₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution p hp ω₀)
    (h3 : StrongLpPath e.vorticity 3 (by norm_num) volume)
    (hTop₀ : MemLp ω₀ ⊤ volume) :
    Flow.IsInvertibleRegularLagrangianFlow (fun t => canonicalVelocity (e.vorticity t))
      e.flow e.inverseFlow :=
  e.regularLagrangianFlow.congr_velocity (e.velocity_ae_eq_canonicalVelocity h3 hTop₀)

end LagrangianEulerEvolution

end EulerLean.Euler
