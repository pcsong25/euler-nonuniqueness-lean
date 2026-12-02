import EulerLean.Euler.GlobalBoundedEulerPhysicalLaws

/-!
# Extending prescribed bounded Euler evolutions on the unit interval

The global construction agrees with a given bounded unit solution at every
closed time. In particular its homeomorphisms agree pointwise with the
original canonical flow maps used to transport the labeled disks.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.GlobalBoundedEulerSolution
open Set MeasureTheory BoundedEulerCanonicalWindow BoundedEulerGlobalFields

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ}

def HomeomorphicTransport (f : Plane → ℝ) (g : ℝ → Slice) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∃ Φ : Plane ≃ₜ Plane, ⇑Φ = (g t).flow ∧ ⇑Φ.symm = (g t).inverse ∧
      MeasurePreserving Φ volume volume) ∧ ∀ x, (g t).vorticity x = f ((g t).inverse x)

structure ExtendsUnit (e : LagrangianEulerEvolution p hp f) (g : ℝ → Slice) : Prop where
  vorticity : ∀ t ∈ Icc (0 : ℝ) 1, e.vorticity t =ᵐ[volume] (g t).vorticity
  velocity : ∀ t ∈ Icc (0 : ℝ) 1, e.velocity t =ᵐ[volume] (g t).velocity
  forward : ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1, e.flow t x = (g t).flow x
  inverse : ∀ t ∈ Icc (0 : ℝ) 1, e.inverseFlow t =ᵐ[volume] (g t).inverse
  canonical_maps : ∀ t ∈ Icc (0 : ℝ) 1,
    CanonicalRegularFlow.forward e.vorticity t = (g t).flow ∧
    CanonicalRegularFlow.inverse e.vorticity t = (g t).inverse

theorem unit_compatibility (e : LagrangianEulerEvolution p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f)
    {g : ℝ → Slice} (hg : IsSolution p hp f g) (htransport : HomeomorphicTransport f g) :
    ExtendsUnit e g := by
  obtain ⟨E, hE⟩ := hg 1 zero_lt_one
  have hd : (fun x => (1:ℝ) * f x) = f := by funext x; simp
  let d := withDatum E hd
  obtain ⟨hw, hu, hX, hY⟩ := BoundedEulerClassUniqueness.uniqueness e d h1 hTop hc
  simp only [d, withDatum, hE.vorticity, hE.velocity, hE.flow, hE.inverse, one_smul, one_mul]
    at hw hu hX hY
  refine ⟨hw, hu, hX, hY, ?_⟩
  have h3 := BoundedEvolutionLpRegularity.strongLp_three e h1 hTop hc
  have hb := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  have hmap := continuous_canonical_forward_inverse e.vorticity_l1 h3
    (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2.le)
  intro t ht
  obtain ⟨⟨Φ, hΦ, hΦinv, _⟩, _⟩ := htransport t ht.1
  have ct : Continuous (fun x : Plane => ((⟨t,ht⟩ : Icc (0:ℝ) 1), x)) :=
    continuous_const.prodMk continuous_id
  have hx : e.flow t =ᵐ[volume] CanonicalRegularFlow.forward e.vorticity t :=
    (EvolutionCanonicalFlow.flow_eq_canonical_forward e h1 hTop h3).mono (fun _ h => h t ht)
  have hy := EvolutionCanonicalFlow.inverse_eq_canonical_inverse e h1 hTop h3 t ht
  exact ⟨Measure.eq_of_ae_eq (hx.symm.trans (hX.mono (fun _ h => h t ht))) (hmap.1.comp ct)
      (hΦ ▸ Φ.continuous),
    Measure.eq_of_ae_eq (hy.symm.trans (hY t ht)) (hmap.2.comp ct) (hΦinv ▸ Φ.symm.continuous)⟩

theorem exists_extension (e : LagrangianEulerEvolution p hp f)
    (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume) (hc : HasCompactSupport f) :
    ∃ g : ℝ → Slice, IsSolution p hp f g ∧ ExtendsUnit e g ∧ HomeomorphicTransport f g ∧
      (∀ T : ℝ, 0 < T → PhysicalLaws T f g) ∧
      (∀ t : ℝ, 0 ≤ t → MemLp (g t).vorticity ⊤ volume ∧
        eLpNorm (g t).vorticity ⊤ volume = eLpNorm f ⊤ volume) ∧
      ∀ G : ℝ → Slice, IsSolution p hp f G → SameFields g G := by
  obtain ⟨g, hsol, _, hmaps, huniq⟩ := exists_unique_global p hp h1 hTop hc
  exact ⟨g, hsol, unit_compatibility e h1 hTop hc hsol hmaps, hmaps,
    fun _ hT => physicalLaws hsol hT, fun _ ht => conserved_essSup hsol hTop ht, huniq⟩

end EulerLean.Euler.GlobalBoundedEulerSolution
