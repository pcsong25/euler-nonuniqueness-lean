import EulerLean.Patch.BootstrapFiniteSections
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Euler.BoundedEulerTransport

/-!
# Canonical representatives for finite material estimates

At every closed physical time the continuous canonical inverse and the
inverse stored in the finite Euler history give the same tagged disk
almost everywhere. The canonical representative is jointly measurable
and can be used for spacetime integration on any common prefix.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFiniteMaterial

open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales BootstrapFinitePair
open scoped ENNReal
variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

def initial (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) : Plane → ℝ :=
  TranslatedDiskLp.density (a q L n) (h.initialCenters mode n i)

def canonicalTags (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) (t : ℝ) (x : Plane) : ℝ :=
  initial h mode n i (CanonicalRegularFlow.inverse (h.evolution mode).vorticity t x)

theorem disk_properties (h : Pair q L N hq) (mode : Fin 2) (n : ℕ) (i : Fin 4) :
    (∀ p : ℝ≥0∞, MemLp (initial h mode n i) p volume) ∧
    (∀ x, 0 ≤ initial h mode n i x) ∧ (∫ x, initial h mode n i x) = 1 ∧
    HasCompactSupport (initial h mode n i) := by
  have he : initial h mode n i = InitialClusterEnergy.translatedDensity (a q L n) (h.initialCenters mode n i) := by
    funext x
    simp only [initial, TranslatedDiskLp.density, InitialClusterEnergy.translatedDensity, sub_eq_add_neg]
  refine ⟨TranslatedDiskLp.memLp _ _, ?_⟩
  rw [he]
  exact ⟨fun x => (InitialClusterEnergy.translatedDensity_nonneg_le _ _ x).1,
    InitialClusterEnergy.integral_translatedDensity (a_pos q L n) _,
    InitialClusterEnergy.hasCompactSupport_translatedDensity (a_pos q L n) _⟩

theorem initial_partition (h : Pair q L N hq) (mode : Fin 2) :
    SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode) =
      HierarchyVelocitySplitting.density q L N strength (initial h mode) := by
  funext x
  rw [SignedHierarchyData.finiteDatum_eq_sum]
  unfold HierarchyVelocitySplitting.density
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  unfold initial
  ring

theorem on_unit (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2) :
    let e := h.evolution mode
    let F := CanonicalRegularFlow.forward e.vorticity
    let G := CanonicalRegularFlow.inverse e.vorticity
    Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (e.vorticity t)) F G ∧
    Flow.ExactTransportOn 1 e.vorticity (SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)) F ∧
    ∀ n i, Flow.ExactTransportOn 1 (canonicalTags h mode n i) (initial h mode n i) F ∧
      AEStronglyMeasurable (Function.uncurry (canonicalTags h mode n i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, canonicalTags h mode n i t =ᵐ[volume] tags h mode n i t := by
  let e := h.evolution mode
  have h₁ := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hTop := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hv : StrongLpPath e.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one (by norm_num : (1 : ℝ) < 3) h3 e.vorticity_lp
  have hf := EvolutionCanonicalFlow.regularLagrangianFlow e h₁ hTop hv
  have hbounds := EvolutionCanonicalFlow.norm_bounds e h₁ hTop
  have hcont := (continuous_canonical_forward_inverse e.vorticity_l1 hv
    (fun t ht => (hbounds t ht).1) (fun t ht => (hbounds t ht).2.le)).2
  refine ⟨hf.on_unit, ?_, fun n i => ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    filter_upwards [e.exactTransport t ht, EvolutionCanonicalFlow.flow_eq_canonical_forward e h₁ hTop hv] with x hx he
    exact (congrArg (e.vorticity t) (he t ht).symm).trans hx
  · exact (Flow.exactTransport_iff_eulerian hf.inverse_at).mpr (fun _ _ => EventuallyEq.rfl)
  · have hm := BoundedEulerTransport.aestronglyMeasurable_inverse_composition hf hcont
      ((disk_properties h mode n i).1 1).aestronglyMeasurable
    rwa [Flow.spacetimeVolume_eq_restrictedTime_prod, Measure.restrict_congr_set Ioo_ae_eq_Icc] at hm
  · intro t ht
    exact (EvolutionCanonicalFlow.inverse_eq_canonical_inverse e h₁ hTop hv t ht).mono
      (fun x hx => congrArg (initial h mode n i) hx.symm)

theorem reference_on_prefix (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, TransportedCanonicalReference.reference T (h.evolution mode).vorticity t =
      reference h mode t :=
  TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 (on_unit h h3 mode).1
    (on_unit h h3 mode).2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)

theorem vanishes_off {h : Pair q L N hq} (h3 : 3 ≤ q) (mode : Fin 2) (n : ℕ) (i : Fin 4)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {S : Set Plane}
    (hs : SourceEssentialSupport.essentialSupport (tags h mode n i t) ⊆ S) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → canonicalTags h mode n i t x = 0 := by
  have hinv := ((h.evolution mode).regularLagrangianFlow.inverse_at t ht).inverse_measurePreserving
  have hprop := disk_properties h mode n i
  have hm : MemLp (tags h mode n i t) 1 volume := (hprop.1 1).comp_measurePreserving hinv
  have hp : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ tags h mode n i t x :=
    Eventually.of_forall fun x => hprop.2.1 ((h.evolution mode).inverseFlow t x)
  filter_upwards [SourceEssentialSupport.ae_zero_outside hm.aestronglyMeasurable hp,
    ((on_unit h h3 mode).2.2 n i).2.2 t ht] with x hx he
  exact fun hnot => he.trans (hx (fun hxS => hnot (hs hxS)))

theorem quantity_congr {f g : Plane → ℝ} (he : f =ᵐ[volume] g) {d : ℝ} (hd : 0 < d) (η age : ℝ) :
    BootstrapPatchQuantity.quantity d η age f = BootstrapPatchQuantity.quantity d η age g := by
  have hc : CorrectedEnergyStatic.center f = CorrectedEnergyStatic.center g :=
    integral_congr_ae (he.mono fun x hx => congrArg (fun w : ℝ => w • x) hx)
  have hs : SourceEssentialSupport.essentialSupport f = SourceEssentialSupport.essentialSupport g :=
    congrArg Measure.support (withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx))
  have hn : CanonicalSpatialRescaling.density d 1 f =ᵐ[volume] CanonicalSpatialRescaling.density d 1 g := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae_eq he] with x hx
    exact congrArg (fun w : ℝ => d^2/1*w) hx
  have hmoment : BootstrapPatchQuantity.moment24 f = BootstrapPatchQuantity.moment24 g := by
    unfold BootstrapPatchQuantity.moment24
    rw [hc]
    exact integral_congr_ae (he.mono fun x hx => congrArg (fun w : ℝ => w*‖x-CorrectedEnergyStatic.center g‖^24) hx)
  simp only [BootstrapPatchQuantity.quantity, BootstrapPatchQuantity.supportRadius, hs, hc, hmoment,
    (VarianceConcentration.variance_deficit_congr he η).1, (VarianceConcentration.variance_deficit_congr hn η).2]

end EulerLean.Patch.BootstrapFiniteMaterial
