import EulerLean.Euler.FiniteDiskCentroidCrossing

/-!
# Explicit finite disk Euler continuity and simultaneous section persistence

Source PDF67–68, Corollary6.6. The fixed finite radii and real signed
strengths define the ORIGINAL initial finite disk sums. Actual center
convergence is the only initial-data limit hypothesis: the proved literal
data theorem supplies the common compact carrier, all finite L1/Lq/top
bounds and both initial quotient limits before the Euler arguments.
No selected subsequence, flow convergence, tag regularity, current support,
centroid jet or crossing certificate is a final hypothesis.

Conclusion is an OUTPUT proposition containing the actual norms, canonical
continuous flow representatives, true density-measure essential supports,
real/complex weighted integrals, velocity means and simultaneous centroid
configuration curves. Every field is discharged in actual. Complete target
spaces are explicit before Bochner moment arguments. The moment integrals
are genuinely integrable and continuous in physical time before their
uniform parameter limit is asserted.

The fixed section acts on the FULL finite centroid configuration. Actual
C1 chain/MVT/IVT proofs give eventual unique interior crossings and
convergence of ANY eventual root selection on one derived common interval.
No per-tag time/section retuning or endpoint-persistence claim occurs.

The source-facing canonical_tags wrapper constructs each material label
using the ORIGINAL stored inverse and proves exact same-flow transport
from its actual MP inverse identities. The canonical maps in the output
are the genuine continuous representatives, not arbitrary null-set values
of the stored RLF. The theorem is sequential continuity on [0,1]; it holds
also for overlapping initial disks, so the source's compact disjoint-center
parameter sets are included. Actual Euler evolutions are supplied as the
objects whose dependence is proved; no finite shooting or main theorem is
claimed by this file.
-/

noncomputable section
namespace EulerLean.Euler.FiniteDiskEulerContinuity
open Set Filter MeasureTheory Compactness Metric
open scoped Topology ENNReal

/-- The actual material disk tag through the ORIGINAL stored a.e. inverse. -/
def tag {q : ℝ} {hq : 1 < q} {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution q hq w₀) (η : ℝ) (c : Plane) (t : ℝ) (x : Plane) : ℝ :=
  Patch.TranslatedDiskLp.density η c (e.inverseFlow t x)

lemma tag_transport {q : ℝ} {hq : 1 < q} {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution q hq w₀) (η : ℝ) (c : Plane) :
    Flow.ExactTransport (tag e η c) (Patch.TranslatedDiskLp.density η c) e.flow :=
  (Flow.exactTransport_iff_eulerian e.regularLagrangianFlow.inverse_at).mpr
    (fun _ _ ↦ Eventually.of_forall (fun _ ↦ rfl))

lemma continuous_tag_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {w₀ : Plane → ℝ}
    (e : LagrangianEulerEvolution q hq₁ w₀) (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {η : ℝ} {c : Plane}
    (ht : Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) e.flow)
    {φ : Plane → E} (hφ : Continuous φ) :
    Continuous (fun t : Icc (0 : ℝ) 1 ↦ ∫ x, μ t x • φ x) := by
  have hp := BoundedMaterialTagContinuity.strongLp_tag hq e h1 hTop ht le_rfl (by simp)
    (Patch.TranslatedDiskLp.memLp η c 1)
  let D := (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ ⊤ volume).toReal
  have hs := TaggedMomentContinuity.disk_tag_carrier hq e h1 hTop (le_refl D) (le_refl ‖c‖) ht
  exact TaggedCentroidC1.continuous_moment hp
    (isCompact_closedBall (0 : Plane) (‖c‖ + η + (2 * Real.pi + 1) * D)) hs hφ

structure Conclusion {J : Type*} [Fintype J] {q : ℝ} {hq₁ : 1 < q}
    (η Γ : J → ℝ) (cn : ℕ → J → Plane) (c : J → Plane)
    (e : ∀ n, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (cn n)))
    (target : LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ c))
    (μn : ℕ → J → ℝ → Plane → ℝ) (μ : J → ℝ → Plane → ℝ) : Prop where
  strong_one : UniformStrongLpConvergence (fun n ↦ (e n).vorticity) target.vorticity 1 le_rfl volume
  strong_q : UniformStrongLpConvergence (fun n ↦ (e n).vorticity) target.vorticity
    (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume
  velocity_top : UniformStrongLpConvergence (fun n ↦ (e n).velocity) target.velocity ⊤ le_top volume
  forward_uniform : TendstoUniformlyOn
    (fun n (p : ℝ × Plane) ↦ CanonicalRegularFlow.forward (e n).vorticity p.1 p.2)
    (fun p ↦ CanonicalRegularFlow.forward target.vorticity p.1 p.2) atTop (Icc (0 : ℝ) 1 ×ˢ univ)
  inverse_uniform : TendstoUniformlyOn
    (fun n (p : ℝ × Plane) ↦ CanonicalRegularFlow.inverse (e n).vorticity p.1 p.2)
    (fun p ↦ CanonicalRegularFlow.inverse target.vorticity p.1 p.2) atTop (Icc (0 : ℝ) 1 ×ˢ univ)
  tag_one : ∀ j, UniformStrongLpConvergence (fun n ↦ μn n j) (μ j) 1 le_rfl volume
  tag_q : ∀ j, UniformStrongLpConvergence (fun n ↦ μn n j) (μ j)
    (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume
  support_hausdorff : ∀ j, TendstoUniformlyOn
    (fun n t ↦ hausdorffDist (Patch.SourceEssentialSupport.essentialSupport (μn n j t))
      (Patch.SourceEssentialSupport.essentialSupport (μ j t))) (fun _ ↦ 0) atTop (Icc (0 : ℝ) 1)
  real_moments : ∀ j (φ : Plane → ℝ), Continuous φ →
    (∀ n, Continuous (fun t : Icc (0 : ℝ) 1 ↦ ∫ x, μn n j t x • φ x)) ∧
    Continuous (fun t : Icc (0 : ℝ) 1 ↦ ∫ x, μ j t x • φ x) ∧
    (∀ n t, t ∈ Icc (0 : ℝ) 1 → Integrable (fun x ↦ μn n j t x • φ x) volume) ∧
    (∀ t, t ∈ Icc (0 : ℝ) 1 → Integrable (fun x ↦ μ j t x • φ x) volume) ∧
    TendstoUniformlyOn (fun n t ↦ ∫ x, μn n j t x • φ x) (fun t ↦ ∫ x, μ j t x • φ x)
      atTop (Icc (0 : ℝ) 1)
  plane_moments : ∀ j (φ : Plane → Plane), Continuous φ →
    (∀ n, Continuous (fun t : Icc (0 : ℝ) 1 ↦ ∫ x, μn n j t x • φ x)) ∧
    Continuous (fun t : Icc (0 : ℝ) 1 ↦ ∫ x, μ j t x • φ x) ∧
    (∀ n t, t ∈ Icc (0 : ℝ) 1 → Integrable (fun x ↦ μn n j t x • φ x) volume) ∧
    (∀ t, t ∈ Icc (0 : ℝ) 1 → Integrable (fun x ↦ μ j t x • φ x) volume) ∧
    TendstoUniformlyOn (fun n t ↦ ∫ x, μn n j t x • φ x) (fun t ↦ ∫ x, μ j t x • φ x)
      atTop (Icc (0 : ℝ) 1)
  mean_products : ∀ n j t, t ∈ Icc (0 : ℝ) 1 →
    Integrable (fun x ↦ μn n j t x • (e n).velocity t x) volume
  limit_mean_products : ∀ j t, t ∈ Icc (0 : ℝ) 1 →
    Integrable (fun x ↦ μ j t x • target.velocity t x) volume
  mean_continuous : ∀ n, Continuous
    (fun t : Icc (0 : ℝ) 1 ↦ fun j ↦ ∫ x, μn n j t x • (e n).velocity t x)
  limit_mean_continuous : Continuous
    (fun t : Icc (0 : ℝ) 1 ↦ fun j ↦ ∫ x, μ j t x • target.velocity t x)
  mean_uniform : TendstoUniformlyOn
    (fun n t j ↦ ∫ x, μn n j t x • (e n).velocity t x)
    (fun t j ↦ ∫ x, μ j t x • target.velocity t x) atTop (Icc (0 : ℝ) 1)
  centroid_extensions : ∃ Bn : ℕ → ℝ → J → Plane, ∃ B : ℝ → J → Plane,
    (∀ n, ContDiff ℝ 1 (Bn n)) ∧ ContDiff ℝ 1 B ∧
    (∀ n t, t ∈ Icc (0 : ℝ) 1 → Bn n t = fun j ↦ ∫ x, μn n j t x • x) ∧
    (∀ t, t ∈ Icc (0 : ℝ) 1 → B t = fun j ↦ ∫ x, μ j t x • x) ∧
    (∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (Bn n) (fun j ↦ ∫ x, μn n j t x • (e n).velocity t x) t) ∧
    (∀ t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt B (fun j ↦ ∫ x, μ j t x • target.velocity t x) t) ∧
    TendstoUniformlyOn Bn B atTop (Icc (0 : ℝ) 1) ∧
    TendstoUniformlyOn (fun n ↦ deriv (Bn n)) (deriv B) atTop (Icc (0 : ℝ) 1)
  crossings : ∀ (H : (J → Plane) → ℝ), ContDiff ℝ 1 H → ∀ t ∈ Ioo (0 : ℝ) 1,
    H (fun j ↦ ∫ x, μ j t x • x) = 0 →
    fderiv ℝ H (fun j ↦ ∫ x, μ j t x • x) (fun j ↦ ∫ x, μ j t x • target.velocity t x) ≠ 0 →
    ∃ l u : ℝ, 0 < l ∧ l < t ∧ t < u ∧ u < 1 ∧
      (∀ᶠ n in atTop, ∃! s : ℝ, s ∈ Icc l u ∧ H (fun j ↦ ∫ x, μn n j s x • x) = 0) ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n in atTop, r n ∈ Icc l u ∧ H (fun j ↦ ∫ x, μn n j (r n) x • x) = 0) →
        Tendsto r atTop (𝓝 t)

theorem actual {J : Type*} [Fintype J] (η Γ : J → ℝ) (hη : ∀ j, 0 < η j)
    {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {cn : ℕ → J → Plane} {c : J → Plane}
    (hc : Tendsto cn atTop (𝓝 c))
    (e : ∀ n, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (cn n)))
    (target : LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ c))
    {μn : ℕ → J → ℝ → Plane → ℝ} {μ : J → ℝ → Plane → ℝ}
    (htn : ∀ n j, Flow.ExactTransport (μn n j) (Patch.TranslatedDiskLp.density (η j) (cn n j)) (e n).flow)
    (ht : ∀ j, Flow.ExactTransport (μ j) (Patch.TranslatedDiskLp.density (η j) (c j)) target.flow) :
    Conclusion η Γ cn c e target μn μ := by
  obtain ⟨h1,hqData,hTop,hνTop,hCS,R,M,L,_,_,_,hs,hM,hL⟩ :=
    Patch.FiniteDiskDataContinuity.inputs η Γ hq₁ hc
  have hStrong := BoundedDataContinuity.whole_sequence hq e hTop hs hM target hνTop hCS h1 hqData
  have hFlow := BoundedDataFlowContinuity.forward_inverse_of_twoTime
    (BoundedDataFlowContinuity.twoTime hq e hTop hs hM hL target hνTop hCS h1 hqData)
  have hcj (j : J) : Tendsto (fun n ↦ cn n j) atTop (𝓝 (c j)) :=
    (continuous_apply j).tendsto c |>.comp hc
  have hTag (j : J) := BoundedMaterialTagContinuity.actual_disk_tags hq e hTop hs hM hL target
    hνTop hCS h1 hqData (hcj j) (hη j) (fun n ↦ htn n j) (ht j)
  have hMeans (j : J) := TaggedVelocityContinuity.actual_disk_means hq e hTop hs hM hL target
    hνTop hCS h1 hqData (hcj j) (hη j) (fun n ↦ htn n j) (ht j)
  refine {
    strong_one := hStrong.1
    strong_q := hStrong.2.1
    velocity_top := hStrong.2.2
    forward_uniform := hFlow.1
    inverse_uniform := hFlow.2
    tag_one := fun j ↦ (hTag j).1
    tag_q := fun j ↦ (hTag j).2
    support_hausdorff := fun j ↦ Patch.TransportedDiskSupport.actual_supports hq e hTop hs hM hL target
      hνTop hCS h1 hqData (hcj j) (hη j) (fun n ↦ htn n j) (ht j)
    real_moments := fun j φ hφ ↦ ⟨
      fun n ↦ continuous_tag_moment hq (e n) (h1.sequence_memLp n) (hTop n) (htn n j) hφ,
      continuous_tag_moment hq target h1.limit_memLp hνTop (ht j) hφ,
      TaggedMomentContinuity.actual_disk_moments hq e hTop hs hM hL target
        hνTop hCS h1 hqData (hcj j) (hη j) (fun n ↦ htn n j) (ht j) hφ⟩
    plane_moments := fun j φ hφ ↦ ⟨
      fun n ↦ continuous_tag_moment hq (e n) (h1.sequence_memLp n) (hTop n) (htn n j) hφ,
      continuous_tag_moment hq target h1.limit_memLp hνTop (ht j) hφ,
      TaggedMomentContinuity.actual_disk_moments hq e hTop hs hM hL target
        hνTop hCS h1 hqData (hcj j) (hη j) (fun n ↦ htn n j) (ht j) hφ⟩
    mean_products := fun n j t htt ↦ (hMeans j).1 n t htt
    limit_mean_products := fun j t htt ↦ (hMeans j).2.1 t htt
    mean_continuous := fun n ↦ continuous_pi (fun j ↦ (hMeans j).2.2.1 n)
    limit_mean_continuous := continuous_pi (fun j ↦ (hMeans j).2.2.2.1)
    mean_uniform := FiniteDiskCentroidCrossing.uniform_pi_on (fun j ↦ (hMeans j).2.2.2.2)
    centroid_extensions := FiniteDiskCentroidCrossing.actual_extensions η Γ hη hq hc e target htn ht
    crossings := fun H hH _ htt hz hd ↦ FiniteDiskCentroidCrossing.actual_crossings η Γ hη hq hc e target htn ht hH htt hz hd }

/-- Source-facing material tags are constructed, rather than required as transport certificates. -/
theorem canonical_tags {J : Type*} [Fintype J] (η Γ : J → ℝ) (hη : ∀ j, 0 < η j)
    {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {cn : ℕ → J → Plane} {c : J → Plane}
    (hc : Tendsto cn atTop (𝓝 c))
    (e : ∀ n, LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ (cn n)))
    (target : LagrangianEulerEvolution q hq₁
      (Patch.TranslatedDiskLp.finiteDensity Finset.univ η Γ c)) :
    Conclusion η Γ cn c e target
      (fun n j ↦ tag (e n) (η j) (cn n j)) (fun j ↦ tag target (η j) (c j)) :=
  actual η Γ hη hq hc e target
    (fun n j ↦ tag_transport (e n) (η j) (cn n j)) (fun j ↦ tag_transport target (η j) (c j))

end EulerLean.Euler.FiniteDiskEulerContinuity
