import EulerLean.Patch.OriginalProposition67
import EulerLean.Euler.GlobalBoundedEulerExtension

/-!
# Global bounded continuations of the finite pairs in Proposition 6.7

Both continuations retain the selected finite data and their labeled disks.
Their canonical maps on the unit interval agree pointwise with the original
canonical maps. All nonnegative times have the same signed partition,
transported by the same global homeomorphism as the total vorticity.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalProposition67Global
open Set MeasureTheory Euler Vortex Scales Compactness BoundedEulerGlobalFields
open GlobalBoundedEulerSolution OriginalAmplificationState OriginalAmplificationAdvance
open OriginalFiniteFamilyData OriginalProposition67
open scoped ENNReal

theorem compact_finiteDatum (q L : ℝ) (N : ℕ) (c : ℕ → Fin 4 → Plane) :
    HasCompactSupport (SignedHierarchyData.finiteDatum q L N c) := by
  let term := fun n (i : Fin 4) (x : Plane) =>
    ConfigurationField.strength i * (Gamma q L n * TranslatedDiskLp.density (a q L n) (c n i) x)
  have hterm (n : ℕ) (i : Fin 4) : HasCompactSupport (term n i) := by
    have hd : HasCompactSupport (TranslatedDiskLp.density (a q L n) (c n i)) := by
      have he : TranslatedDiskLp.density (a q L n) (c n i) =
          InitialClusterEnergy.translatedDensity (a q L n) (c n i) := by
        funext x
        simp only [TranslatedDiskLp.density, InitialClusterEnergy.translatedDensity, sub_eq_add_neg]
      exact he ▸ InitialClusterEnergy.hasCompactSupport_translatedDensity (a_pos q L n) (c n i)
    exact (hd.mul_left (f := fun _ : Plane => Gamma q L n)).mul_left
      (f := fun _ : Plane => ConfigurationField.strength i)
  have he : SignedHierarchyData.finiteDatum q L N c = ∑ n ∈ Finset.range N, ∑ i : Fin 4, term n i := by
    funext x
    simpa only [Finset.sum_apply, term] using SignedHierarchyData.finiteDatum_eq_sum q L N c x
  rw [he]
  exact HasCompactSupport.finset_sum fun n _ => HasCompactSupport.finset_sum fun i _ => hterm n i

variable {s : Settings} {N : ℕ} {hq : 1 < s.q}

def tag (f : FiniteFamily s N hq) (ψ : ℝ) (κ : Branch) (g : ℝ → Slice)
    (k : ℕ) (i : Fin 4) (t : ℝ) (x : Plane) : ℝ :=
  TranslatedDiskLp.density (a s.q s.L k) (paddedCenters f ψ κ k i) ((g t).inverse x)

structure GlobalData (f : FiniteFamily s N hq) (ψ : ℝ) (κ : Branch) (g : ℝ → Slice) : Prop where
  solution : IsSolution s.q hq (initialDatum f ψ κ) g
  extends_unit : ExtendsUnit (evolution f ψ κ) g
  homeomorphisms : HomeomorphicTransport (initialDatum f ψ κ) g
  physical_laws : ∀ T : ℝ, 0 < T → PhysicalLaws T (initialDatum f ψ κ) g
  bounded : ∀ t : ℝ, 0 ≤ t → MemLp (g t).vorticity ⊤ volume ∧
    eLpNorm (g t).vorticity ⊤ volume = eLpNorm (initialDatum f ψ κ) ⊤ volume
  unique_fields : ∀ G : ℝ → Slice, IsSolution s.q hq (initialDatum f ψ κ) G → SameFields g G
  original_tags : ∀ k ≤ N, ∀ i : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
    f.tags ψ (branchMode κ) k i t =ᵐ[volume] tag f ψ κ g k i t
  material_tags : ∀ k ≤ N, ∀ i : Fin 4, ∀ t : ℝ, 0 ≤ t → ∀ x : Plane,
    tag f ψ κ g k i t ((g t).flow x) = TranslatedDiskLp.density (a s.q s.L k) (paddedCenters f ψ κ k i) x
  tag_support : ∀ k ≤ N, ∀ i : Fin 4, ∀ t : ℝ, 0 ≤ t →
    SourceEssentialSupport.essentialSupport (tag f ψ κ g k i t) =
      (g t).flow '' Metric.closedBall (paddedCenters f ψ κ k i) (a s.q s.L k)
  partition : ∀ t : ℝ, 0 ≤ t → ∀ x : Plane, (g t).vorticity x =
    ∑ k ∈ Finset.range (N+1), ∑ i : Fin 4,
      (Gamma s.q s.L k * ConfigurationField.strength i) * tag f ψ κ g k i t x

theorem extend_branch (f : FiniteFamily s N hq) (ψ : ℝ) (κ : Branch) :
    ∃ g : ℝ → Slice, GlobalData f ψ κ g := by
  have h1 : MemLp (initialDatum f ψ κ) 1 volume := by
    rw [datum_eq_finiteDatum]; exact OriginalFiniteDiskNorms.mem_finite _ _ _ _ _
  have htop : MemLp (initialDatum f ψ κ) ⊤ volume := by
    rw [datum_eq_finiteDatum]; exact OriginalFiniteDiskNorms.mem_finite _ _ _ _ _
  have hc : HasCompactSupport (initialDatum f ψ κ) := by
    rw [datum_eq_finiteDatum]; exact compact_finiteDatum _ _ _ _
  obtain ⟨g, hs, he, hm, hl, hb, hu⟩ := exists_extension (evolution f ψ κ) h1 htop hc
  have material (k : ℕ) (i : Fin 4) (t : ℝ) (ht : 0 ≤ t) (x : Plane) :
      tag f ψ κ g k i t ((g t).flow x) =
        TranslatedDiskLp.density (a s.q s.L k) (paddedCenters f ψ κ k i) x := by
    obtain ⟨⟨Φ, hΦ, hΦinv, _⟩, _⟩ := hm t ht
    simp only [tag, ← hΦ, ← hΦinv, Φ.symm_apply_apply]
  refine ⟨g, hs, he, hm, hl, hb, hu, ?_, fun k _ i t ht x => material k i t ht x, ?_, ?_⟩
  · intro k hk i t ht
    filter_upwards [he.inverse t ht] with x hx
    rw [OriginalFiniteFamilyPartition.tag_eq_pullback f ψ κ k hk i t x]
    exact congrArg _ hx
  · intro k _ i t ht
    obtain ⟨⟨Φ, hΦ, _, _⟩, _⟩ := hm t ht
    have hflow := (hl (t+1) (by linarith)).regularFlow.inverse_at t ⟨ht, by linarith⟩
    let c := paddedCenters f ψ κ k i
    let r := a s.q s.L k
    have hsupport := TransportedDiskSupport.essentialSupport_disk (a_pos s.q s.L k) c
    have hcompact : IsCompact (SourceEssentialSupport.essentialSupport (TranslatedDiskLp.density r c)) := by
      rw [hsupport]; exact isCompact_closedBall _ _
    have hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ TranslatedDiskLp.density r c x :=
      Filter.Eventually.of_forall (fun x => DiskDensity.density_nonneg r (x + -c))
    have h := SourceEssentialSupport.essentialSupport_eq_image hflow
      (Filter.Eventually.of_forall (material k i t ht)) (TranslatedDiskLp.memLp r c 1) hpos hcompact
      (hΦ ▸ Φ.continuous)
    rwa [hsupport] at h
  · intro t ht x
    rw [(hm t ht).2, datum_eq_finiteDatum, SignedHierarchyData.finiteDatum_eq_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    unfold tag
    ring

/-- One fixed choice of hierarchy scale precedes all positive finite cutoffs.
The global continuations restrict to the same physical amplification data. -/
theorem exists_family {q : ℝ} (hq : 3 ≤ q) (Lbase : ℝ) :
    ∃ b : Settings, CofinalOriginalAmplification.Choices q
      (max 1 HierarchySourceDefectBoundC1.shapeConstant) (1/64) (1/16) (1/512) (1/2) (1/128) b ∧
    ∃ Ccore > 0, ∃ L ≥ Lbase, ∃ hq₀ : 1 < b.q,
      ∀ N : ℕ, 1 ≤ N → ∃ f : FiniteFamily (atScale b L) N hq₀, ∃ ψ T : ℝ,
        PhysicalData f ψ T b.B Ccore (1/64) (1/2) ∧
        ∃ G : Branch → ℝ → Slice, ∀ κ, GlobalData f ψ κ (G κ) := by
  obtain ⟨b, hb, Ccore, hC, L, hL, hq₀, h⟩ := OriginalProposition67.exists_family hq Lbase
  refine ⟨b, hb, Ccore, hC, L, hL, hq₀, ?_⟩
  intro N hN
  obtain ⟨f, ψ, T, hf⟩ := h N hN
  have hg := extend_branch f ψ
  exact ⟨f, ψ, T, hf, fun κ => (hg κ).choose, fun κ => (hg κ).choose_spec⟩

end EulerLean.Patch.OriginalProposition67Global
