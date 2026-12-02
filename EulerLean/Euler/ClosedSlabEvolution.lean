import EulerLean.Euler.Definition11Representative
import EulerLean.Euler.RegularFlowFieldCongruence
import EulerLean.Euler.WeakEulerAE

/-!
# Preserve the whole unit Euler evolution under literal closed-slab equality

Source Definition1.1/Theorem1.2, p.3. A genuinely selected larger history
may change the functions outside the physical unit slab. Literal equality
at EVERY closed unit time preserves the original pressure, actual unit
flow/inverse, full unforced momentum, strong paths and all individual
transport/conservation conclusions. No outside Euler PDE is inferred.
Spacetime equality comes from membership in the actual measured slab,
not an uncountable intersection of exceptional sets or reverse Fubini.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.ClosedSlabEvolution
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem spacetime_eq {E : Type*} {f g : ℝ→Plane→E}
    (h : ∀ t∈Icc (0 : ℝ) 1,f t=g t) :
    Function.uncurry f=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry g := by
  have hMem : ∀ᵐ z ∂WeakEquation.spacetimeVolume,z∈WeakEquation.spacetimeSlab :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  filter_upwards [hMem] with z hz
  exact congrFun (h z.1 (Ioo_subset_Icc_self hz.1)) z.2

theorem weakTransport {a b : ℝ→Plane→ℝ} {a₀ : Plane→ℝ} {u v : ℝ→Plane→Plane}
    (h : HasWeakTransportWithInitial a a₀ u)
    (ha : ∀ t∈Icc (0 : ℝ) 1,b t=a t) (hu : ∀ t∈Icc (0 : ℝ) 1,v t=u t) :
    HasWeakTransportWithInitial b a₀ v := by
  intro ψ hψ
  have hEq : transportDensity a u ψ=ᵐ[WeakEquation.spacetimeVolume]transportDensity b v ψ := by
    have hMem : ∀ᵐ z ∂WeakEquation.spacetimeVolume,z∈WeakEquation.spacetimeSlab :=
      ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
    filter_upwards [hMem] with z hz
    simp only [transportDensity,ha z.1 (Ioo_subset_Icc_self hz.1),hu z.1 (Ioo_subset_Icc_self hz.1)]
  have hp:=h ψ hψ
  exact ⟨hp.1.congr hEq,hp.2.1,by rw [←integral_congr_ae hEq];exact hp.2.2⟩

def evolution {p : ℝ} {hp : 1<p} {ω₀ : Plane→ℝ}
    (e : LagrangianEulerEvolution p hp ω₀) (ω : ℝ→Plane→ℝ) (u : ℝ→Plane→Plane)
    (hω : ∀ t∈Icc (0 : ℝ) 1,ω t=e.vorticity t)
    (hu : ∀ t∈Icc (0 : ℝ) 1,u t=e.velocity t) : LagrangianEulerEvolution p hp ω₀ where
  vorticity:=ω
  velocity:=u
  pressure:=e.pressure
  flow:=e.flow
  inverseFlow:=e.inverseFlow
  vorticity_measurable:=e.vorticity_measurable.congr (spacetime_eq hω).symm
  velocity_measurable:=e.velocity_measurable.congr (spacetime_eq hu).symm
  vorticity_l1:=e.vorticity_l1.congr_ae
    (fun t ht=>Eventually.of_forall (fun x=>(congrFun (hω t ht) x).symm))
  vorticity_lp:=e.vorticity_lp.congr_ae
    (fun t ht=>Eventually.of_forall (fun x=>(congrFun (hω t ht) x).symm))
  canonical:=by intro t ht;rw [hω t ht,hu t ht];exact e.canonical t ht
  regularLagrangianFlow:=e.regularLagrangianFlow.congr_velocity (spacetime_eq hu).symm
  exactTransport:=by intro t ht;rw [hω t ht];exact e.exactTransport t ht
  initialVorticity:=by rw [hω 0 (by norm_num)];exact e.initialVorticity
  weakEuler:=e.weakEuler.congr_velocity (spacetime_eq hu).symm

theorem conclusions {p : ℝ} {hp : 1<p} {ω₀ : Plane→ℝ}
    (e : LagrangianEulerEvolution p hp ω₀) (h : Theorem12EvolutionConclusions e)
    (ω : ℝ→Plane→ℝ) (u : ℝ→Plane→Plane)
    (hω : ∀ t∈Icc (0 : ℝ) 1,ω t=e.vorticity t)
    (hu : ∀ t∈Icc (0 : ℝ) 1,u t=e.velocity t) :
    Theorem12EvolutionConclusions (evolution e ω u hω hu) := by
  refine ⟨?_,weakTransport h.vorticity_transport hω hu,?_,?_,?_⟩
  · intro R hR
    exact (h.velocity_local_l2 R hR).congr_ae
      (fun t ht=>Eventually.of_forall (fun x=>(congrFun (hu t ht) x).symm))
  · intro B hB
    exact weakTransport (h.renormalized_transport B hB)
      (fun t ht=>funext (fun x=>congrArg B (congrFun (hω t ht) x))) hu
  · intro r hr hI t ht
    change eLpNorm (ω t) r volume=eLpNorm ω₀ r volume
    rw [hω t ht]
    exact h.finite_norms r hr hI t ht
  · intro B hB t ht
    change Integrable (fun x=>B (ω t x)) volume ∧ (∫ x:Plane,B (ω t x))=∫ x:Plane,B (ω₀ x)
    rw [hω t ht]
    exact h.casimirs B hB t ht

end EulerLean.Euler.ClosedSlabEvolution
