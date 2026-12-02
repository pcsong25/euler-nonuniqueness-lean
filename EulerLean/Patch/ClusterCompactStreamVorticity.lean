import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Euler.CompactStreamVorticityPath

/-!
# Actual canonical vorticity of a transported cluster plus compact stream

The literal density is the signed transported cluster plus Delta_x Pe/(2*pi).
The ORIGINAL physical RLF may have arbitrary velocity. Component transport
and initial L1/L-infinity data give the cluster's true current memberships,
conserved norms and strong L1/L3 paths. Actual compact stream calculus then
supplies the added density's certificates. Finite extended-norm triangle
bounds precede every real conversion. Singular integrabilities precede the
canonical sum identity at EVERY spatial point.

No prescribed density-path, uniform norm bound, auxiliary flow, centroid,
component support or Euler hypothesis is supplied or concluded here.
-/

noncomputable section
namespace EulerLean.Patch.ClusterCompactStreamVorticity

open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι]

def vorticity (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (Pe : ℝ × Plane → ℝ)
    (t : ℝ) (x : Plane) : ℝ :=
  ClusterVarianceDynamics.clusterVorticity ε μ t x + CompactStreamVorticityPath.vorticity Pe t x

theorem initial_cluster_memLp (ε : ι → ℝ) (μ₀ : ι → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp (ClusterEnergy.vorticity ε μ₀) p volume := by
  have hi := ClusterEnergy.memLp_vorticity ε μ₀ h1
  have hT := ClusterEnergy.memLp_vorticity ε μ₀ hTop
  by_cases hpt : p = ⊤
  · simpa only [hpt] using hT
  · have hpr : (1 : ℝ) ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpt hp
    simpa only [ENNReal.ofReal_toReal hpt] using Flow.RegularFlowStrongTransport.memLp_of_one_top hi hT hpr

variable {T : ℝ} (ε : ι → ℝ) {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
variable {u X Y : ℝ → Plane → Plane}
variable (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
variable (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
variable (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)

include hflow htransport h1 hTop

theorem cluster_memLp_at {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MemLp (ClusterVarianceDynamics.clusterVorticity ε μ t) p volume :=
  (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
    (TransportedClusterCanonicalRegularity.exactTransportOn ε htransport)
    (initial_cluster_memLp ε μ₀ h1 hTop hp) t ht).1

variable {Pe : ℝ × Plane → ℝ} (hPe : ContDiff ℝ (⊤ : ℕ∞) Pe) (hcPe : HasCompactSupport Pe)

include hPe hcPe

theorem memLp_at {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MemLp (vorticity ε μ Pe t) p volume :=
  (cluster_memLp_at ε hflow htransport h1 hTop hp ht).add (CompactStreamVorticityPath.memLp_at hPe hcPe t p)

theorem continuous_toLp_one :
    Continuous (fun t : Icc (0 : ℝ) T =>
      (memLp_at ε hflow htransport h1 hTop hPe hcPe le_rfl t.property).toLp (vorticity ε μ Pe t)) := by
  have ht := TransportedClusterCanonicalRegularity.exactTransportOn ε htransport
  have hn1 := ClusterEnergy.memLp_vorticity ε μ₀ h1
  have hc := Flow.RegularFlowStrongTransport.continuous_toLp_one hflow ht hn1
  have hs := CompactStreamVorticityPath.continuous_toLp_on hPe hcPe (p := 1) le_rfl T
  apply (hc.add hs).congr
  intro t
  exact (MemLp.toLp_add
    (cluster_memLp_at ε hflow htransport h1 hTop le_rfl t.property)
    (CompactStreamVorticityPath.memLp_at hPe hcPe t 1)).symm

theorem continuous_toLp_three :
    by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T =>
        (memLp_at ε hflow htransport h1 hTop hPe hcPe (by norm_num : (1 : ℝ≥0∞) ≤ 3) t.property).toLp
          (vorticity ε μ Pe t)) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have ht := TransportedClusterCanonicalRegularity.exactTransportOn ε htransport
  have hn1 := ClusterEnergy.memLp_vorticity ε μ₀ h1
  have hnT := ClusterEnergy.memLp_vorticity ε μ₀ hTop
  have hc := Flow.RegularFlowStrongTransport.continuous_toLp_three hflow ht hn1 hnT
  have hs := CompactStreamVorticityPath.continuous_toLp_on hPe hcPe (p := 3) (by norm_num) T
  apply (hc.add hs).congr
  intro t
  exact (MemLp.toLp_add
    (cluster_memLp_at ε hflow htransport h1 hTop (by norm_num : (1 : ℝ≥0∞) ≤ 3) t.property)
    (CompactStreamVorticityPath.memLp_at hPe hcPe t 3)).symm

/-- Actual current memberships make the extended triangle RHS finite
BEFORE any toReal inequality is used. -/
theorem uniform_norm_bound : ∃ M ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
    (eLpNorm (vorticity ε μ Pe t) 1 volume).toReal + (eLpNorm (vorticity ε μ Pe t) ⊤ volume).toReal ≤ M := by
  obtain ⟨Ms, hMs, hStream⟩ := CompactStreamVorticityPath.uniform_norm_bound hPe hcPe
  let ν₀ := ClusterEnergy.vorticity ε μ₀
  have hn1 : MemLp ν₀ 1 volume := ClusterEnergy.memLp_vorticity ε μ₀ h1
  have hnT : MemLp ν₀ ⊤ volume := ClusterEnergy.memLp_vorticity ε μ₀ hTop
  have ht := TransportedClusterCanonicalRegularity.exactTransportOn ε htransport
  have hsum (t : ℝ) (htm : t ∈ Icc (0 : ℝ) T) (p : ℝ≥0∞) (hp : 1 ≤ p) :
      (eLpNorm (vorticity ε μ Pe t) p volume).toReal ≤
        (eLpNorm (ClusterVarianceDynamics.clusterVorticity ε μ t) p volume).toReal +
          (eLpNorm (CompactStreamVorticityPath.vorticity Pe t) p volume).toReal := by
    have hm := cluster_memLp_at ε hflow htransport h1 hTop hp htm
    have hs := CompactStreamVorticityPath.memLp_at hPe hcPe t p
    have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm.eLpNorm_ne_top, hs.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hm.aestronglyMeasurable hs.aestronglyMeasurable hp)
    change (eLpNorm (vorticity ε μ Pe t) p volume).toReal ≤
      (eLpNorm (ClusterVarianceDynamics.clusterVorticity ε μ t) p volume +
        eLpNorm (CompactStreamVorticityPath.vorticity Pe t) p volume).toReal at he
    simpa only [ENNReal.toReal_add hm.eLpNorm_ne_top hs.eLpNorm_ne_top] using he
  refine ⟨(eLpNorm ν₀ 1 volume).toReal + (eLpNorm ν₀ ⊤ volume).toReal + Ms,
    add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hMs, ?_⟩
  intro t htm
  have hh := add_le_add (hsum t htm 1 le_rfl) (hsum t htm ⊤ le_top)
  rw [(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow ht hn1 t htm).2,
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow ht hnT t htm).2] at hh
  have hs := hStream t
  linarith only [hh, hs]

/-- Genuine singular row integrabilities precede the actual canonical
sum. The stream part is exactly the compact stream's physical J gradient. -/
theorem canonicalVelocity_at {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
    Integrable (fun y : Plane => vorticity ε μ Pe t y • kernel (x - y)) volume ∧
      canonicalVelocity (vorticity ε μ Pe t) x =
        canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x +
          StreamTestDerivatives.streamTest Pe (t, x) := by
  have hc := integrable_vorticity_smul_kernel
    (cluster_memLp_at ε hflow htransport h1 hTop le_rfl ht)
    (cluster_memLp_at ε hflow htransport h1 hTop (by norm_num : (1 : ℝ≥0∞) ≤ 3) ht) x
  have hs := CompactStreamVorticityPath.canonicalVelocity_at hPe hcPe t x
  refine ⟨integrable_vorticity_smul_kernel
    (memLp_at ε hflow htransport h1 hTop hPe hcPe le_rfl ht)
    (memLp_at ε hflow htransport h1 hTop hPe hcPe (by norm_num : (1 : ℝ≥0∞) ≤ 3) ht) x, ?_⟩
  calc
    _ = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x +
        canonicalVelocity (CompactStreamVorticityPath.vorticity Pe t) x := by
      change (∫ y : Plane, (ClusterVarianceDynamics.clusterVorticity ε μ t y +
        CompactStreamVorticityPath.vorticity Pe t y) • kernel (x - y)) = _
      simp_rw [add_smul]
      exact integral_add hc hs.1
    _ = _ := by rw [hs.2]; rfl

end EulerLean.Patch.ClusterCompactStreamVorticity
