import EulerLean.Patch.SourceNormalizationExteriorC1
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.ClusterImpulse

/-!
# Actual hierarchy remote source and normalized centroid identification

Source PDF pp.23--24,30--32. An INITIAL finite signed partition and SAME
canonical-total/tag RLF derive the physical hardcoded exterior of the
WHOLE observed four-component cluster as the actual field of ALL OTHER
indices, retaining all four source tags and the inclusive cutoff.
Initial total L1/Top are derived from the initial partition/tag data;
current norms and genuine singular rows precede every canonical split.

The unshifted source normalization then identifies the actual unit-epsilon
hardcoded normalized exterior with the normalized actual REMOTE field.
Probability components have density factor d_n^2, NOT d_n^2/Gamma_n;
their exact existing restarted-component equality is already proved.
Honest current configuration carriers and transported Top membership give
BOTH original/normalized weighted first moments before actual centroid
normalization. No current decomposition, center identity, norm/jet,
normalized transport/PDE, future carrier, phase, budget or history
construction certificate is assumed. All queried times are genuinely
inside the original CLOSED physical slab; no endpoint time jet is used.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
open Set MeasureTheory Euler ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal

private theorem initial_total_memLp (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    (μ₀ : ℕ → Fin 4 → Plane → ℝ) {Ω₀ : Plane → ℝ}
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    {p : ℝ≥0∞} (hμ : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) p volume) : MemLp Ω₀ p volume := by
  have hD : MemLp (HierarchyVelocitySplitting.density q L N ε μ₀) p volume :=
    memLp_finsetSum (Finset.range (N+1)) (fun k hk =>
      memLp_finsetSum Finset.univ (fun j _ =>
        (hμ k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j).const_mul (Scales.Gamma q L k*ε j)))
  exact (memLp_congr_ae hInit).mpr hD

/-- The INITIAL partition and SAME canonical transport identify the genuine
physical remote exterior, after actual total/cluster kernel integrability. -/
theorem physical_exterior (q L : ℝ) {N n : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ)
    {T : ℝ} {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
    Integrable (fun y : Plane => Ω t y • kernel (x-y)) volume ∧
      Integrable (fun y : Plane => ClusterVarianceDynamics.clusterVorticity
        (fun j => Scales.Gamma q L n*ε j) (μ n) t y • kernel (x-y)) volume ∧
      ClusterVarianceDynamics.exteriorField (fun j => Scales.Gamma q L n*ε j) (μ n)
        (fun s => canonicalVelocity (Ω s)) t x=
        HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t) x := by
  have hTotal := TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩ
    (initial_total_memLp q L N ε μ₀ hInit h1) (initial_total_memLp q L N ε μ₀ hInit hTop)
    μ μ₀ htr hInit h1 hTop t ht x
  have hC1 (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (h1 n hnN j) t ht).1
  have hCT (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t ht).1
  have hCluster := ClusterImpulse.canonical_vorticity (fun j => Scales.Gamma q L n*ε j)
    (fun j => μ n j t) hC1 hCT x
  have hClusterI := integrable_vorticity_smul_kernel_of_memLp_one_top
    (ClusterEnergy.memLp_vorticity (fun j => Scales.Gamma q L n*ε j) (fun j => μ n j t) hC1)
    (ClusterEnergy.memLp_vorticity (fun j => Scales.Gamma q L n*ε j) (fun j => μ n j t) hCT) x
  refine ⟨hTotal.1,hClusterI,?_⟩
  change canonicalVelocity (Ω t) x-
    canonicalVelocity (ClusterEnergy.vorticity (fun j => Scales.Gamma q L n*ε j) (fun j => μ n j t)) x=_
  rw [hTotal.2.2.2.2,hCluster,HierarchyVelocitySplitting.total_split q L hnN]
  simp only [HierarchyVelocitySplitting.configuration]
  abel

/-- The literal normalized hardcoded source is the actual normalized REMOTE
all-other-index field, at the SAME clock and unshifted spatial point. -/
theorem normalized_exterior (q L : ℝ) {N n : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ)
    {T : ℝ} {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (tin s : ℝ) (ht : time tin (Scales.tau q L n) s ∈ Icc (0 : ℝ) T) (y : Plane) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let t := time tin τ s
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    Integrable (fun x : Plane => Ω t x • kernel (d • y-x)) volume ∧
      Integrable (fun x : Plane => ClusterVarianceDynamics.clusterVorticity
        (fun j => Scales.Gamma q L n*ε j) (μ n) t x • kernel (d • y-x)) volume ∧
      Integrable (fun z : Plane => ClusterVarianceDynamics.clusterVorticity ε ν s z • kernel (y-z)) volume ∧
      ClusterVarianceDynamics.exteriorField (fun j => Scales.Gamma q L n*ε j) (μ n)
        (fun t => canonicalVelocity (Ω t)) t (d • y)=V t (d • y) ∧
      ClusterVarianceDynamics.exteriorField ε ν un s y=velocity tin τ d V s y := by
  have hPhysical := physical_exterior q L hnN ε hflow hΩ μ μ₀ htr hInit h1 hTop _ ht (Scales.d q L n • y)
  have hNormalized := SourceNormalizationExteriorC1.transported_exteriorField (τ := Scales.tau q L n)
    (Scales.d_pos q L n) (Scales.Gamma_pos q L n) rfl tin ε hflow
    (htr n hnN) (h1 n hnN) (hTop n hnN) s ht y
  refine ⟨hPhysical.1,hPhysical.2.1,hNormalized.2.1,hPhysical.2.2,?_⟩
  rw [hNormalized.2.2]
  change (Scales.tau q L n/Scales.d q L n) • _=_
  rw [hPhysical.2.2]
  rfl

/-- Actual CURRENT carrier and transported Top give BOTH weighted moments
BEFORE the literal normalized centroid value is identified at each query. -/
theorem normalized_centers_at (q L : ℝ) {N n : ℕ} (hnN : n ≤ N)
    {T : ℝ} {Ω : ℝ → Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (tin s : ℝ) (ht : time tin (Scales.tau q L n) s ∈ Icc (0 : ℝ) T) (Z : Plane) (δ : ℝ)
    (hcarrier : ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n) →
        μ n j (time tin (Scales.tau q L n) s) x=0) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let t := time tin τ s
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    ∀ j : Fin 4,
      Integrable (fun x : Plane => μ n j t x • x) volume ∧
      Integrable (fun y : Plane => ν j s y • y) volume ∧
      ClusterCorrectedTransport.centers ν j s=
        SourceNormalizationJetsC1.centers tin τ d (ClusterCorrectedTransport.centers (μ n)) j s := by
  dsimp only
  intro j
  have hCurrentTop :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) _ ht).1
  exact SourceProbabilityMoments.centroid (Scales.d_pos q L n) hCurrentTop (hcarrier j)

end EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
