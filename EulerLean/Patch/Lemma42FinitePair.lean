import EulerLean.Patch.Lemma42StageGeometry

/-! A physical representative for the derivative at the endpoints of the prescribed
finite Euler pair. Bounded Euler uniqueness identifies its transported disks at
every unit time with the input pair, including their centroids and pointwise fields. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Lemma42FinitePair
open Set Filter MeasureTheory Euler TransportMoment Vortex.ConfigurationField
open BootstrapFinitePair BootstrapRegimeGeometry OriginalFiniteFamilyData
open scoped ENNReal

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

def datum (h : Pair q L N hq) (κ : Compactness.Branch) : Plane → ℝ :=
  SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters (branchMode κ))

def initial (h : Pair q L N hq) (κ : Compactness.Branch) (n : ℕ) (i : Fin 4) : Plane → ℝ :=
  TranslatedDiskLp.density (Scales.a q L n) (h.initialCenters (branchMode κ) n i)

private theorem initial_eq (h : Pair q L N hq) (κ : Compactness.Branch) (n : ℕ) (i : Fin 4) :
    initial h κ n i = InitialClusterEnergy.translatedDensity (Scales.a q L n) (h.initialCenters (branchMode κ) n i) := by
  funext x
  simp only [initial,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]

private theorem compact_initial (h : Pair q L N hq) (κ : Compactness.Branch) (n : ℕ) (i : Fin 4) :
    HasCompactSupport (initial h κ n i) := by
  rw [initial_eq]
  exact InitialClusterEnergy.hasCompactSupport_translatedDensity (Scales.a_pos q L n) _

private theorem partition (h : Pair q L N hq) (κ : Compactness.Branch) :
    datum h κ = HierarchyVelocitySplitting.density q L N strength (initial h κ) := by
  funext x
  rw [datum,SignedHierarchyData.finiteDatum_eq_sum]
  unfold HierarchyVelocitySplitting.density
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro i _
  unfold initial
  ring

private theorem compact_datum (h : Pair q L N hq) (κ : Compactness.Branch) : HasCompactSupport (datum h κ) := by
  let f := fun n i => (fun _ : Plane => Scales.Gamma q L n*strength i) • initial h κ n i
  have hh : datum h κ = ∑ n ∈ Finset.range (N+1), ∑ i : Fin 4, f n i := by
    rw [partition]
    funext x
    simp only [HierarchyVelocitySplitting.density,Finset.sum_apply,smul_eq_mul,Pi.mul_apply,f]
  rw [hh]
  exact HasCompactSupport.finset_sum (fun n _ => HasCompactSupport.finset_sum (fun i _ => (compact_initial h κ n i).smul_left))

private theorem geometry_congr {δ c t : ℝ} {σ : ℕ → ℝ} {Z : Plane} {a b : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (hab : ∀ n ≤ N, ∀ i, a n i t =ᵐ[volume] b n i t)
    (hgeo : ClosedNonselfExteriorEstimates.GeometryAt q L δ c N b σ t Z) :
    ClosedNonselfExteriorEstimates.GeometryAt q L δ c N a σ t Z := by
  have hc (n : ℕ) (hn : n ≤ N) (i : Fin 4) : centroid (a n i) t = centroid (b n i) t := by
    exact integral_congr_ae ((hab n hn i).mono fun x hx => congrArg (fun r : ℝ => r • x) hx)
  refine ⟨hgeo.lower,hgeo.upper,?_,?_,?_⟩
  · intro n hn i
    filter_upwards [hab n hn i,hgeo.coarse n hn i] with y hy hz
    simpa only [hy] using hz
  · intro n hn i j hj
    rw [hc n hn i,hc n hn j]
    exact hgeo.separation n hn i j hj
  · intro n hn i
    rw [hc n hn i]
    filter_upwards [hab n hn i,hgeo.core n hn i] with y hy hz
    simpa only [hy] using hz

/-- The representative agrees on the full closed window, even when the input
flow is given only as a measurable representative of its regular flow. -/
def Agrees (h : Pair q L N hq) (ν : Compactness.Branch → ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  ∀ κ t, t ∈ Icc (0 : ℝ) 1 → ∀ k ≤ N, ∀ i, ν κ k i t =ᵐ[volume] tags h (branchMode κ) k i t

theorem fields_agree {h : Pair q L N hq} {ν : Compactness.Branch → ℕ → Fin 4 → ℝ → Plane → ℝ} (hν : Agrees h ν)
    (κ : Compactness.Branch) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : n ≤ N) (i : Fin 4) :
    centroid (ν κ n i) t = BootstrapFinitePair.centers h (branchMode κ) n t i ∧
    (HierarchyExteriorFiniteGradient.field q L N n strength (fun k j => ν κ k j t) =
      HierarchyExteriorFiniteGradient.field q L N n strength (fun k j => tags h (branchMode κ) k j t)) ∧
    HierarchyVelocitySplitting.nonself q L N n i strength (fun k j => ν κ k j t) =
      HierarchyVelocitySplitting.nonself q L N n i strength (fun k j => tags h (branchMode κ) k j t) := by
  have hv (k : ℕ) (hk : k≤N) (j : Fin 4) (x : Plane) :
      canonicalVelocity (ν κ k j t) x = canonicalVelocity (tags h (branchMode κ) k j t) x := by
    apply integral_congr_ae
    filter_upwards [hν κ t ht k hk j] with y hy
    rw [hy]
  have he : HierarchyExteriorFiniteGradient.field q L N n strength (fun k j => ν κ k j t) =
      HierarchyExteriorFiniteGradient.field q L N n strength (fun k j => tags h (branchMode κ) k j t) := by
    funext x
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j _
    rw [hv k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) j]
  refine ⟨integral_congr_ae ((hν κ t ht n hn i).mono fun x hx => congrArg (fun r : ℝ => r • x) hx),he,?_⟩
  funext x
  simp only [HierarchyVelocitySplitting.nonself,he]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hv n hn j]

/-- A single extension of the given finite pair works at every index and on
every simultaneous stopped prefix. Its construction precedes the regime. -/
theorem exists_extensions (h : Pair q L N hq) :
    ∃ μ : Compactness.Branch → ℕ → Fin 4 → ℝ → Plane → ℝ,
      let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
      (∀ κ, ∃ (R : ℝ) (X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)),
        PreservedHierarchyExteriorCosts.Preserves q L N strength (datum h κ) R X (initial h κ) (μ κ)) ∧
      Agrees h ν ∧
      ∀ (C : Constants) (ref : ℝ → Vortex.VortexState) (H : ℝ) (direction : ℕ → Circle),
        3≤q → Real.log 8 ≤ L → Real.log 2 ≤ 3*Scales.alpha q*L → Scales.h L/2 ≤ C.δloc →
        Lemma42StageGeometry.Static C ref → Lemma42StageGeometry.Entry C h H → Geometry C h H ref direction →
        (∀ n ≤ N, PreservedHierarchyExteriorCosts.Bounds q L H C.δloc (C.cstar/2) N n strength ν (fun κ => reference h (branchMode κ))) ∧
        ∀ κ t, t ∈ Icc (0 : ℝ) H → ∀ n ≤ N, ∀ i, ClosedNonselfExteriorEstimates.At q L C.cstar N n strength
          (ν κ) i t (Lemma42StageGeometry.allowance C h H (branchMode κ) t n) := by
  have hdata (κ : Compactness.Branch) (p : ℝ≥0∞) : MemLp (datum h κ) p volume :=
    OriginalFiniteDiskNorms.mem_finite _ _ _ _ p
  have hf (κ : Compactness.Branch) := BoundedEulerFlow.exists_limit_regularFlow (hdata κ 1) (hdata κ ⊤) (compact_datum h κ)
  choose R _hR hsup X hX _hflow using hf
  obtain ⟨μ,hpres,hbounds⟩ := Lemma42.on_stopped_histories q L N (datum h) (initial h) (fun κ => hdata κ 1)
    (fun κ => hdata κ ⊤) hsup hX (fun κ => Filter.EventuallyEq.of_eq (partition h κ))
    (fun _ _ _ _ => TranslatedDiskLp.memLp _ _ 1) (fun _ _ _ _ => TranslatedDiskLp.memLp _ _ ⊤)
    (fun κ n _ i => compact_initial h κ n i) (fun _ _ _ _ => Filter.Eventually.of_forall fun _ => DiskDensity.density_nonneg _ _)
    (fun κ n _ i => by rw [initial_eq]; exact InitialClusterEnergy.integral_translatedDensity (Scales.a_pos q L n) _)
  let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
  have hν : Agrees h ν := by
    intro κ t ht k hk i
    obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hpres κ
    have he := (hh.2.2.1 k hk i).2.2 t ht
    obtain ⟨P,hP⟩ := JointPressure.exists_joint_pressure_constructed (hdata κ 1) (hdata κ ⊤) (hsup κ) (hX κ)
    let e := BoundedEulerEvolution.evolution q hq (hdata κ 1) (hdata κ ⊤) (hsup κ) (hX κ) hP
    have hInv := BoundedEulerClassUniqueness.inverseFlow_eq_ae e (h.evolution (branchMode κ))
      (hdata κ 1) (hdata κ ⊤) (compact_datum h κ) t ht
    change μ κ k i (1+t) =ᵐ[volume] _
    rw [he]
    filter_upwards [hInv] with x hx
    change initial h κ k i (e.inverseFlow t x) = initial h κ k i ((h.evolution (branchMode κ)).inverseFlow t x)
    rw [hx]
  refine ⟨μ,fun κ => ⟨R κ,X κ,hpres κ⟩,hν,?_⟩
  intro C ref H direction h3 hL hScale hmargin hs hm hg
  apply hbounds H C.δloc C.cstar (fun κ => reference h (branchMode κ)) (fun κ => Lemma42StageGeometry.allowance C h H (branchMode κ))
    hg.1.1 hg.1.2 h3 hL hScale hg.2.1.1 hg.2.1.2.1.le hg.2.1.2.2.2.2.1 hmargin
  intro κ t ht
  exact geometry_congr (hν κ t ⟨ht.1,ht.2.trans hg.1.2⟩) (Lemma42StageGeometry.of_regime hs hm hg _ _ ht)

end EulerLean.Patch.Lemma42FinitePair
