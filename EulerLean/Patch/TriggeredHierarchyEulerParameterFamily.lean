import EulerLean.Patch.TriggeredHierarchyInitialData

/-!
# One actual Euler family for the original top-index rotation

Source PDF69: fix one quiet initial datum and one prior outgoing central
state. Only ONE real initial angle is varied. The exact initial densities
and centers are those of TriggeredHierarchyInitialData; lower disks remain
literal original quiet disks at time0, with unchanged radii and signs.
No outgoing orbit or quiet parameter is chosen again in this module.

The proved common finite initial carrier is chosen BEFORE every angle.
Actual regularized total factories and genuine pressures then construct
complete original unforced canonical Euler evolutions on physical [0,1].
Only their SAME selected inverse maps define all unsigned tags. Canonical
RLFs, exact total/tag transport, initial trace, joint measurability, current
L1/Top norms, finite essential carriers and pointwise signed partition are
proved outputs, rather than desired PDE data supplied by a caller.

Genuine current probability and physical/normalized first integrability
precede the actual spatially normalized centroid identity. The existing
finite-disk uniqueness/continuity theorem gives joint angle/time moments
for every continuous observable, for these SAME selected evolutions.
No continuity of the independently chosen regularized factories, pressure
or phase path is assumed. Time here remains physical time on [0,1].

No future equality with quiet lower tags, triggered stage geometry,
relative forcing, crossing, nested shooting, nonuniqueness or complete
Proposition6.7 is asserted. The actual source application uses the SAME
prior Proposition2.4 witness already retained by the initial-data module;
there is no later disk, age, clock or physical phase reset.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyEulerParameterFamily
open Set Filter MeasureTheory Euler Vortex TriggeredHierarchyInitialData
open QuietHierarchyEulerParameterFamily (Indices Parameters radii strengths)
open scoped Topology ENNReal

variable {q L B : ℝ} {N : ℕ} (p : Parameters q L B N) (v : VortexState)

def tag {hq : 1<q} (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (initial q L B p v ψ))
    (ψ : ℝ) (j : Indices N) : ℝ→Plane→ℝ :=
  FiniteDiskEulerContinuity.tag (e ψ) (radii q L j) (centers q L B p v ψ j)

def TagData {hq : 1<q} (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (initial q L B p v ψ)) : Prop :=
  ∀ ψ,
    Flow.IsInvertibleRegularLagrangianFlowOn 1
      (fun t => canonicalVelocity ((e ψ).vorticity t)) (e ψ).flow (e ψ).inverseFlow ∧
    Flow.ExactTransportOn 1 (e ψ).vorticity (initial q L B p v ψ) (e ψ).flow ∧
    (e ψ).vorticity 0=initial q L B p v ψ ∧
    AEStronglyMeasurable (Function.uncurry (e ψ).vorticity)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ∧
    ∀ j : Indices N,
      Flow.ExactTransportOn 1 (tag p v e ψ j) (initialTag q L B p v ψ j) (e ψ).flow ∧
      tag p v e ψ j 0=initialTag q L B p v ψ j ∧
      AEStronglyMeasurable (Function.uncurry (tag p v e ψ j))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ∧
      (∀ t∈Icc (0 : ℝ) 1, MemLp (tag p v e ψ j t) 1 volume ∧
        eLpNorm (tag p v e ψ j t) 1 volume=eLpNorm (initialTag q L B p v ψ j) 1 volume ∧
        MemLp (tag p v e ψ j t) ⊤ volume ∧
        eLpNorm (tag p v e ψ j t) ⊤ volume=eLpNorm (initialTag q L B p v ψ j) ⊤ volume) ∧
      ∃ R>0, ∀ t∈Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
        x∉Metric.closedBall (0 : Plane) R → tag p v e ψ j t x=0

def FactoryData {hq : 1<q} (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (initial q L B p v ψ)) : Prop :=
  let h1 : ∀ ψ, MemLp (initial q L B p v ψ) 1 volume :=
    fun _ => TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  let hTop : ∀ ψ, MemLp (initial q L B p v ψ) ⊤ volume :=
    fun _ => TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  ∃ R>0, ∃ hs : ∀ ψ x, x∉Metric.closedBall (0 : Plane) R → initial q L B p v ψ x=0,
    ∃ X : ℝ→ℕ→ℝ→C(CompactLabelTransport.Labels R,Plane),
    ∃ hX : ∀ ψ k, RegularizedEuler.Conclusion (initial q L B p v ψ) (h1 ψ) k R (X ψ k),
    ∃ P : ℝ→ℝ→Plane→ℝ,
    ∃ hP : ∀ ψ, BoundedEulerTimeAverages.JointPoissonPressure
      (BoundedEulerFlow.field (initial q L B p v ψ) R (X ψ)) (P ψ),
    ∀ ψ, e ψ=BoundedEulerEvolution.evolution q hq (h1 ψ) (hTop ψ) (hs ψ) (hX ψ) (hP ψ)

def PartitionData {hq : 1<q} (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (initial q L B p v ψ)) : Prop :=
  ∀ ψ t x, (e ψ).vorticity t x=∑ j : Indices N,strengths q L j*tag p v e ψ j t x

def normalizedCenters {hq : 1<q}
    (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (initial q L B p v ψ))
    (ψ t : ℝ) (n : Fin (N+1)) (i : Fin 4) : Plane :=
  (Scales.d q L n)⁻¹ • ∫ x : Plane,tag p v e ψ (n,i) t x • x

def MomentData {hq : 1<q} (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (initial q L B p v ψ)) : Prop :=
  ∀ ψ (n : Fin (N+1)) (i : Fin 4) t, t∈Icc (0 : ℝ) 1 →
    (∀ x, 0≤tag p v e ψ (n,i) t x) ∧ (∫ x : Plane, tag p v e ψ (n,i) t x)=1 ∧
      Integrable (fun x : Plane => tag p v e ψ (n,i) t x • x) volume ∧
      Integrable (fun y : Plane => CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (tag p v e ψ (n,i) t) y • y) volume ∧
      CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (tag p v e ψ (n,i) t))=normalizedCenters p v e ψ t n i

theorem continuous_tag_moments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {hq₁ : 1<q} (hq : 3≤q)
    (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₁ (initial q L B p v ψ))
    (j : Indices N) {φ : Plane→E} (hφ : Continuous φ) :
    Continuous (fun z : ℝ×Icc (0 : ℝ) 1 => ∫ x : Plane, tag p v e z.1 j z.2 x • φ x) := by
  have h := FiniteDiskParameterContinuity.continuous_moments (radii q L) (strengths q L)
    (fun j => Scales.a_pos q L j.1) hq (centers q L B p v) (continuous_centers p v) e j hφ
  exact ContinuousMap.continuous_uncurry_of_continuous
    (⟨_,h⟩ : C(ℝ,C(Icc (0 : ℝ) 1,E)))

theorem exists_family (hq : 3≤q) :
    ∃ e : ∀ ψ : ℝ,LagrangianEulerEvolution q (by linarith : 1<q) (initial q L B p v ψ),
      (∀ ψ, Theorem12EvolutionConclusions (e ψ)) ∧ TagData (hq := by linarith) p v e ∧
      PartitionData (hq := by linarith) p v e ∧ FactoryData (hq := by linarith) p v e ∧ MomentData (hq := by linarith) p v e ∧
      Continuous (fun z : ℝ×Icc (0 : ℝ) 1 => normalizedCenters (hq := by linarith) p v e z.1 z.2) ∧
      ∀ ψ (n : Fin (N+1)), (n : ℕ)<N → ∀ i : Fin 4,
        tag (hq := by linarith) p v e ψ (n,i) 0=TranslatedDiskLp.density (radii q L (n,i))
          (QuietHierarchyEulerParameterFamily.centers q L B p (n,i)) := by
  classical
  have hq₁ : 1<q := by linarith
  have h1 (ψ : ℝ) : MemLp (initial q L B p v ψ) 1 volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  have hTop (ψ : ℝ) : MemLp (initial q L B p v ψ) ⊤ volume :=
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _
  obtain ⟨R,hR,hs⟩ := common_initial_carrier p v
  choose X hX using fun ψ k => RegularizedEuler.exists_on_label_ball (h1 ψ) (hTop ψ) (hs ψ) k
  choose P hP using fun ψ => JointPressure.exists_joint_pressure_constructed (h1 ψ) (hTop ψ) (hs ψ) (hX ψ)
  let e (ψ : ℝ) := BoundedEulerEvolution.evolution q hq₁ (h1 ψ) (hTop ψ) (hs ψ) (hX ψ) (hP ψ)
  have hTag : TagData p v e := by
    intro ψ
    have hdata (j : Indices N) := ConstructedCanonicalTagData.properties
      (h1 ψ) (hTop ψ) (hs ψ) (hX ψ)
      (TranslatedDiskLp.memLp (radii q L j) (centers q L B p v ψ j) 1)
      (TranslatedDiskLp.memLp (radii q L j) (centers q L B p v ψ j) ⊤)
      (by
        have heq : TranslatedDiskLp.density (radii q L j) (centers q L B p v ψ j)=
            InitialClusterEnergy.translatedDensity (radii q L j) (centers q L B p v ψ j) := by
          funext x
          simp only [TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
        rw [heq]
        exact InitialClusterEnergy.hasCompactSupport_translatedDensity (Scales.a_pos q L j.1) _)
    have hd := hdata (0,0)
    refine ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,fun j => ?_⟩
    have hh := hdata j
    obtain ⟨Rt,hRt,hsRt,_⟩ := hh.2.2.2.2.2.2.2.2
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1,Rt,hRt,hsRt⟩
  have hMoment : MomentData p v e := by
    intro ψ n i t ht
    let μ := tag p v e ψ (n,i)
    have hTagAt := (hTag ψ).2.2.2.2 (n,i)
    have hCurTop : MemLp (μ t) ⊤ volume := (hTagAt.2.2.2.1 t ht).2.2.1
    obtain ⟨Rt,_,hsRt⟩ := hTagAt.2.2.2.2
    have hm := SourceProbabilityMoments.centroid (Scales.d_pos q L n) hCurTop (hsRt t ht)
    have hmass0 : (∫ x : Plane, initialTag q L B p v ψ (n,i) x)=1 := by
      simpa only [initialTag,radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using
        InitialClusterEnergy.integral_translatedDensity (Scales.a_pos q L n) (centers q L B p v ψ (n,i))
    have hmass : (∫ x : Plane,μ t x)=1 := by
      exact (integral_comp_measurePreserving ((hTag ψ).1.inverse_at t ht).inverse_measurePreserving
        (TranslatedDiskLp.memLp (radii q L (n,i)) (centers q L B p v ψ (n,i)) 1).aestronglyMeasurable).trans hmass0
    exact ⟨fun x => DiskDensity.density_nonneg _ _,hmass,hm.1,hm.2.1,hm.2.2⟩
  have hCenters : Continuous (fun z : ℝ×Icc (0 : ℝ) 1 => normalizedCenters p v e z.1 z.2) := by
    apply continuous_pi
    intro n
    apply continuous_pi
    intro i
    exact (continuous_tag_moments p v hq e (n,i) continuous_id).const_smul ((Scales.d q L n)⁻¹ : ℝ)
  refine ⟨e,fun ψ => BoundedEulerEvolution.theorem12Conclusions q hq₁
    (h1 ψ) (hTop ψ) (hs ψ) (hX ψ) (hP ψ),hTag,?_,?_,hMoment,hCenters,?_⟩
  · intro ψ t x
    rfl
  · exact ⟨R,hR,hs,X,hX,P,hP,fun _ => rfl⟩
  · intro ψ n hn i
    exact ((hTag ψ).2.2.2.2 (n,i)).2.1.trans (lower_initial_eq p v ψ n hn i).2

end EulerLean.Patch.TriggeredHierarchyEulerParameterFamily
