import EulerLean.Foundation.MovingL1CarrierIntegral
import Mathlib.Topology.TietzeExtension

/-!
# Original local scalar moments from a genuine strong L1 path

The ORIGINAL scalar need only be continuous on ONE compact active
parameter/spatial tube. Primary real Tietze extension constructs a
continuous test agreeing there; the tube's actual spatial projection is
one common compact carrier. The existing strong-L1 carrier integral
proves genuine raw integrability before continuity. Weighted AE equality
then transfers both conclusions to the literal original scalar moment.

The density need not be pointwise continuous or jointly measurable, and
no scalar time derivative, global scalar regularity or endpoint jet is
assumed. The parameter space is arbitrary and the normed parameter group
need not be finite dimensional. Closed physical time is obtained by
instantiating the parameter space with the original closed interval.
This supplies the continuity input of endpoint scalar FTC; actual rate
integrability and compact-interior AC remain separate obligations.
-/

noncomputable section
namespace EulerLean.LocalL1MomentContinuity
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem continuous_moment {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E]
    {K : Set (E × Plane)} (hK : IsCompact K) {P : E × Plane → ℝ}
    (hP : ContinuousOn P K) (c : A → E) (hc : Continuous c)
    (μ : A → Plane → ℝ) (hμ : ∀ a, MemLp (μ a) 1 volume)
    (hμc : Continuous (fun a => (hμ a).toLp (μ a)))
    (hTube : ∀ a, ∀ᵐ y ∂(volume : Measure Plane), μ a y ≠ 0 → (c a, y) ∈ K) :
    (∀ a, Integrable (fun y => μ a y * P (c a, y)) volume) ∧
      Continuous (fun a => ∫ y, μ a y * P (c a, y)) := by
  let f : C(K, ℝ) := ⟨fun p => P p,
    hP.comp_continuous continuous_subtype_val (fun p => p.property)⟩
  obtain ⟨Q, hQ⟩ := f.exists_restrict_eq hK.isClosed
  have hQP (p : E × Plane) (hp : p ∈ K) : Q p = P p :=
    congrArg (fun F : C(K, ℝ) => F ⟨p, hp⟩) hQ
  let D : Set Plane := Prod.snd '' K
  have hD : IsCompact D := hK.image continuous_snd
  have hs (a : A) : ∀ᵐ y ∂(volume : Measure Plane), y ∉ D → μ a y = 0 := by
    filter_upwards [hTube a] with y hy hn
    by_contra hz
    exact hn ⟨(c a, y), hy hz, rfl⟩
  have hF : Continuous (fun p : A × Plane => Q (c p.1, p.2)) :=
    Q.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  have hh := MovingL1CarrierIntegral.continuous_weighted hD μ hμ hμc hs
    (fun a y => Q (c a, y)) hF
  have he (a : A) : (fun y => μ a y • Q (c a, y)) =ᵐ[volume]
      (fun y => μ a y * P (c a, y)) := by
    filter_upwards [hTube a] with y hy
    by_cases hz : μ a y = 0
    · simp only [hz, zero_smul, zero_mul]
    · simp only [hQP (c a, y) (hy hz), smul_eq_mul]
  exact ⟨fun a => (hh.1 a).congr (he a), hh.2.congr (fun a => integral_congr_ae (he a))⟩

end EulerLean.LocalL1MomentContinuity
