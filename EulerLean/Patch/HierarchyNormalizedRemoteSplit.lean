import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Vortex.SourceProjectedExteriorDifference

/-!
# The actual normalized remote field split by hierarchy index

Source PDF p.53, Proposition5.5: split the exterior into k<n and n<k<=N,
retaining ALL four tags and every ORIGINAL signed Gamma_k*epsilon_j.
The observed ENTIRE configuration is absent. Literal range/Ico indices
handle n=0 and n=N, with the original inclusive cutoff.

The SAME original canonical-total/tag transport and INITIAL signed finite
partition first derive actual current L1/Top and genuine physical kernel
rows, including the signed rows. The proved source normalization supplies
the transformed singular row and identifies the literal hardcoded exterior.
Only then are actual finite fields split and spatially recentered.

The original clock is t=tin+tau_n*s and the unshifted point is x=d_n*y.
A fixed normalized spatial center m gives physical center d_n*m; both
partial fields have the EXACT factor tau_n/d_n and subtract their value
at that fixed physical center. The field identity holds for EVERY x,
hence on the whole closed receiver ball0,2 without a containment oracle.
The actual projected functional retains its forward-chart Jacobian;
constant cancellation and additivity derive the exact two projected sums.

Any actual query mean may be substituted for m. No centroid identity,
moving-frame velocity, mean time jet, chart regularity, phase choice,
relative norm envelope or lower-patch agreement is assumed or inferred.
This is an exact algebra/normalization leaf, not source(5.22), an estimate
of either relative field, a crossing or an Euler history construction.
The original q,L and clock are unchanged before all finite cutoffs.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedRemoteSplit
open Set Filter MeasureTheory Euler SourceNormalizationJetsC1
open Vortex FullChartSmooth SourceProjectedExteriorDifference
open scoped ENNReal

/-- All four signed tags at every larger physical source k<n. -/
def lower (q L : ℝ) (n : ℕ) (ε : Fin 4 → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (t : ℝ) (x : Plane) : Plane :=
  ∑ k ∈ Finset.range n, HierarchyVelocitySplitting.configuration q L ε (fun k j => μ k j t) k x

/-- All four signed tags at every smaller physical source n<k<=N. -/
def upper (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (t : ℝ) (x : Plane) : Plane :=
  ∑ k ∈ Finset.Ico (n+1) (N+1), HierarchyVelocitySplitting.configuration q L ε (fun k j => μ k j t) k x

/-- Frozen-query spatial recentering, AFTER the original unshifted normalization.
The physical center is d*m; no moving-frame velocity is subtracted. -/
def centered (tin τ d : ℝ) (V : ℝ → Plane → Plane) (s : ℝ) (m x : Plane) : Plane :=
  (τ/d) • (V (time tin τ s) (d • m+d • x)-V (time tin τ s) (d • m))

theorem centered_zero (tin τ d : ℝ) (V : ℝ → Plane → Plane) (s : ℝ) (m : Plane) :
    centered tin τ d V s m 0 = 0 := by
  simp only [centered,smul_zero,add_zero,sub_self]

private theorem erased_indices {n N : ℕ} (hnN : n ≤ N) :
    (Finset.range (N+1)).erase n = Finset.range n ∪ Finset.Ico (n+1) (N+1) := by
  ext k
  simp only [Finset.mem_erase,Finset.mem_range,Finset.mem_union,Finset.mem_Ico]
  omega

/-- Exact physical split, keeping the observed ENTIRE four-component cluster removed. -/
theorem physical_split (q L : ℝ) {n N : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (x : Plane) :
    HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t) x =
      lower q L n ε μ t x+upper q L N n ε μ t x := by
  have hdis : Disjoint (Finset.range n) (Finset.Ico (n+1) (N+1)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hki
    have hkn := Finset.mem_range.mp hk
    have hnk := (Finset.mem_Ico.mp hki).1
    omega
  change (∑ k ∈ (Finset.range (N+1)).erase n,
    HierarchyVelocitySplitting.configuration q L ε (fun k j => μ k j t) k x) = _
  rw [erased_indices hnN,Finset.sum_union hdis]
  rfl

/-- INITIAL signed partition and SAME original transport derive the actual normalized
split and its source-coordinate projection. The equalities hold globally in x. -/
theorem normalized_exterior_split (q L : ℝ) {N n : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ)
    {T : ℝ} {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (tin s : ℝ) (ht : time tin (Scales.tau q L n) s ∈ Icc (0 : ℝ) T) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let t := time tin τ s
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField ε ν un
    (∀ k ≤ N, ∀ j z,
      Integrable (fun y : Plane => μ k j t y • kernel (z-y)) volume ∧
      Integrable (fun y : Plane => (Scales.Gamma q L k*ε j) • (μ k j t y • kernel (z-y))) volume) ∧
    (∀ z, Integrable (fun y : Plane => ClusterVarianceDynamics.clusterVorticity ε ν s y • kernel (z-y)) volume) ∧
    (∀ m x : Plane, Vn s (m+x)-Vn s m =
      centered tin τ d (lower q L n ε μ) s m x+centered tin τ d (upper q L N n ε μ) s m x) ∧
    ∀ (m : Plane) (θ₀ : ℝ) (p : FullChartSmooth.Parameters),
      projected θ₀ p (fun x => Vn s (m+x)) =
        projected θ₀ p (centered tin τ d (lower q L n ε μ) s m)+
        projected θ₀ p (centered tin τ d (upper q L N n ε μ) s m) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let t := time tin τ s
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField ε ν un
  have hC1 (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) t ht).1
  have hCT (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (hTop k hk j) t ht).1
  -- These genuine original rows precede any finite canonical sum identity.
  have hRows (k : ℕ) (hk : k ≤ N) (j : Fin 4) (z : Plane) :=
    integrable_vorticity_smul_kernel_of_memLp_one_top (hC1 k hk j) (hCT k hk j) z
  have hSigned (k : ℕ) (hk : k ≤ N) (j : Fin 4) (z : Plane) :
      Integrable (fun y : Plane => (Scales.Gamma q L k*ε j) • (μ k j t y • kernel (z-y))) volume := by
    simpa only [smul_smul,smul_eq_mul] using
      integrable_vorticity_smul_kernel_of_memLp_one_top
        ((hC1 k hk j).const_mul (Scales.Gamma q L k*ε j))
        ((hCT k hk j).const_mul (Scales.Gamma q L k*ε j)) z
  have hNormalized (z : Plane) := HierarchyNormalizedSourceIdentificationC1.normalized_exterior
    q L hnN ε hflow hΩ μ μ₀ htr hInit h1 hTop tin s ht z
  have hField (z : Plane) : Vn s z =
      (τ/d) • (lower q L n ε μ t (d • z)+upper q L N n ε μ t (d • z)) := by
    calc
      Vn s z = velocity tin τ d
          (fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)) s z :=
        (hNormalized z).2.2.2.2
      _ = _ := by
        change (τ/d) • HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t) (d • z) = _
        rw [physical_split q L hnN ε μ t (d • z)]
  have hSplit (m x : Plane) : Vn s (m+x)-Vn s m =
      centered tin τ d (lower q L n ε μ) s m x+centered tin τ d (upper q L N n ε μ) s m x := by
    rw [hField,hField]
    simp only [centered,smul_add,smul_sub,t,smul_add]
    exact (sub_add_sub_comm _ _ _ _).symm
  refine ⟨fun k hk j z => ⟨hRows k hk j z,hSigned k hk j z⟩,
    fun z => (hNormalized z).2.2.1,hSplit,?_⟩
  intro m θ₀ p
  calc
    projected θ₀ p (fun x => Vn s (m+x)) =
        projected θ₀ p (fun x => Vn s (m+x)-Vn s m) := by
      simpa only [add_zero] using (projected_center θ₀ p (fun x => Vn s (m+x))).symm
    _ = projected θ₀ p (centered tin τ d (lower q L n ε μ) s m+
        centered tin τ d (upper q L N n ε μ) s m) := by
      congr 1
      exact funext (hSplit m)
    _ = _ := projected_add θ₀ p _ _

end EulerLean.Patch.HierarchyNormalizedRemoteSplit
