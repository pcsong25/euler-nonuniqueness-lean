import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Euler.RestartedCanonicalScaling
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# The ACTUAL hardcoded source exterior under normalization (3.11)

Source PDF pp.23--24. Probability components are d^2*mu(t,d*y),
NOT divided by Gamma. Their epsilon-weighted total is the normalized
TOTAL physical Gamma*epsilon cluster, with divisor Gamma. Genuine
physical total L1/L3 and BOTH original/transformed singular kernel-row
integrabilities precede the actual canonical convolution identity.
Thus original u minus the WHOLE physical canonical cluster normalizes
to exactly normalized u minus the WHOLE normalized canonical cluster.

No finite-convolution linearity oracle, desired field identity, PDE,
normalized transport/flow certificate, endpoint jet, phase, budget or
history construction is input. A SAME original transport corollary
derives current L1/L3 from initial L1/Top by actual inverse MP transport.
The original unshifted clock and coordinates are retained throughout.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizationExteriorC1
open Set MeasureTheory Euler CanonicalSpatialRescaling SourceNormalizationJetsC1
open scoped ENNReal
variable {ι : Type*}

/-- The source probability component has density divisor ONE. -/
def components (tin τ d : ℝ) (μ : ι → ℝ → Plane → ℝ) (i : ι) (s : ℝ) : Plane → ℝ :=
  density d 1 (μ i (time tin τ s))

/-- Exact agreement with the already-proved original restarted component definition. -/
theorem components_eq_restarted {d Γ τ : ℝ} (hτ : τ=d^2/Γ)
    (tin : ℝ) (μ : ι → ℝ → Plane → ℝ) :
    components tin τ d μ = fun i => RestartedCanonicalScaling.component d Γ tin (μ i) := by
  funext i s x
  simp only [components,RestartedCanonicalScaling.component,RestartedCanonicalScaling.density,
    CanonicalSpatialFlowScaling.slope,time,hτ]

variable [Fintype ι]

/-- Pure original finite-density algebra, BEFORE applying any singular integral. -/
theorem cluster_probability_density {d Γ : ℝ} (hΓ : 0 < Γ)
    (ε : ι → ℝ) (μ : ι → Plane → ℝ) :
    ClusterEnergy.vorticity ε (fun i => density d 1 (μ i))=
      density d Γ (ClusterEnergy.vorticity (fun i => Γ*ε i) μ) := by
  funext y
  simp only [ClusterEnergy.vorticity,density,div_one,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- Actual total kernel rows are integrable BEFORE the canonical cluster is identified. -/
theorem canonical_cluster {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ε : ι → ℝ) (μ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (h3 : ∀ i, MemLp (μ i) 3 volume) (y : Plane) :
    Integrable (fun x : Plane => ClusterEnergy.vorticity (fun i => Γ*ε i) μ x • kernel (d • y-x)) volume ∧
      Integrable (fun z : Plane => ClusterEnergy.vorticity ε (fun i => density d 1 (μ i)) z • kernel (y-z)) volume ∧
      canonicalVelocity (ClusterEnergy.vorticity ε (fun i => density d 1 (μ i))) y=
        (d/Γ) • canonicalVelocity (ClusterEnergy.vorticity (fun i => Γ*ε i) μ) (d • y) := by
  have hW1 := ClusterEnergy.memLp_vorticity (fun i => Γ*ε i) μ h1
  have hW3 := ClusterEnergy.memLp_vorticity (fun i => Γ*ε i) μ h3
  have hOriginal := integrable_vorticity_smul_kernel hW1 hW3 (d • y)
  have hScaled := canonicalVelocity_density hd Γ hW1 hW3 y
  rw [← cluster_probability_density hΓ ε μ] at hScaled
  exact ⟨hOriginal,hScaled.1,hScaled.2⟩

/-- The exterior is the ORIGINAL u minus the canonical WHOLE physical signed cluster. -/
theorem exteriorField {d Γ τ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (s : ℝ) (y : Plane)
    (h1 : ∀ i, MemLp (μ i (time tin τ s)) 1 volume)
    (h3 : ∀ i, MemLp (μ i (time tin τ s)) 3 volume) :
    Integrable (fun x : Plane => ClusterVarianceDynamics.clusterVorticity (fun i => Γ*ε i) μ
      (time tin τ s) x • kernel (d • y-x)) volume ∧
      Integrable (fun z : Plane => ClusterVarianceDynamics.clusterVorticity ε (components tin τ d μ) s z • kernel (y-z)) volume ∧
      ClusterVarianceDynamics.exteriorField ε (components tin τ d μ) (velocity tin τ d u) s y=
        velocity tin τ d (ClusterVarianceDynamics.exteriorField (fun i => Γ*ε i) μ u) s y := by
  have hCan := canonical_cluster hd hΓ ε (fun i => μ i (time tin τ s)) h1 h3 y
  refine ⟨hCan.1,hCan.2.1,?_⟩
  have hc : τ/d=d/Γ := by
    rw [hτ]
    field_simp
  change (τ/d) • u (time tin τ s) (d • y)-
      canonicalVelocity (ClusterEnergy.vorticity ε (fun i => density d 1 (μ i (time tin τ s)))) y=
    (τ/d) • (u (time tin τ s) (d • y)-
      canonicalVelocity (ClusterEnergy.vorticity (fun i => Γ*ε i) (fun i => μ i (time tin τ s))) (d • y))
  rw [hCan.2.2,hc,smul_sub]

/-- SAME original transport supplies current memberships from INITIAL L1/Top,
including a genuine queried closed endpoint; no current-norm certificate is input. -/
theorem transported_exteriorField {d Γ τ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hτ : τ=d^2/Γ)
    (tin : ℝ) (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (s : ℝ) (ht : time tin τ s ∈ Icc (0 : ℝ) T) (y : Plane) :
    Integrable (fun x : Plane => ClusterVarianceDynamics.clusterVorticity (fun i => Γ*ε i) μ
      (time tin τ s) x • kernel (d • y-x)) volume ∧
      Integrable (fun z : Plane => ClusterVarianceDynamics.clusterVorticity ε (components tin τ d μ) s z • kernel (y-z)) volume ∧
      ClusterVarianceDynamics.exteriorField ε (components tin τ d μ) (velocity tin τ d u) s y=
        velocity tin τ d (ClusterVarianceDynamics.exteriorField (fun i => Γ*ε i) μ u) s y := by
  have hCurrent1 (i : ι) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) (h1 i) _ ht).1
  have hInitial3 (i : ι) : MemLp (μ₀ i) 3 volume := by
    simpa only [ENNReal.ofReal_ofNat] using
      Flow.RegularFlowStrongTransport.memLp_of_one_top (h1 i) (hTop i) (by norm_num : (1 : ℝ) ≤ 3)
  have hCurrent3 (i : ι) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) (hInitial3 i) _ ht).1
  exact exteriorField hd hΓ hτ tin ε μ u s y hCurrent1 hCurrent3

end EulerLean.Patch.SourceNormalizationExteriorC1
