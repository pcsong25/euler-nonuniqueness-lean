import EulerLean.Patch.HierarchyVelocitySplitting
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# Original transported total vorticity equals its actual signed hierarchy

Source PDF pp.30--32, identification of the physical finite canonical
field used in the material-gradient identity. The original RLF transports
both total vorticity and every original tag. Its actual inverse MP map
pulls back the INITIAL AE finite-partition identity. A genuine finite
intersection of the tag equalities then proves the CURRENT total density
identity at EVERY closed time, for the inclusive cutoff and all four tags.

Actual initial total/tag L1 and L-infinity membership gives current true
membership through the same inverse transport. The original total,
finite-density and individual tag kernel rows are genuinely integrable
BEFORE canonical congruence and the already proved finite-sum identity.
The actual canonical total equals both the canonical signed tag density
and the literal signed velocity sum at EVERY observation point.

No current density/velocity decomposition, numerical height, new PDE,
flow replacement, phase adjustment or relation between two different
finite histories is assumed. In particular, this does not assert that
two finite branches share a datum, nor identify an arbitrary drift with
its canonical representative. Original clocks, maps, Gamma and signs
remain unchanged.
-/

noncomputable section
namespace EulerLean.Patch.TransportedHierarchyIdentification
open Set Filter MeasureTheory Euler
open scoped ENNReal

theorem density_ae_eq_at (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} (hΩ : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    Ω t =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t) := by
  let s : Finset ℕ := Finset.range (N+1)
  have hi := hflow.inverse_at t ht
  have hΩback := (hi.transport_iff (Ω t) Ω₀).mp (hΩ t ht)
  have hInitial := hi.inverse_measurePreserving.quasiMeasurePreserving.ae_eq hInit
  have hback : ∀ᵐ y ∂(volume : Measure Plane), ∀ k ∈ s, ∀ j : Fin 4,
      μ k j t y=μ₀ k j (Y t y) :=
    (eventually_all_finset s).mpr (fun k hk => eventually_all.mpr (fun j =>
      (hi.transport_iff (μ k j t) (μ₀ k j)).mp
        (htr k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j t ht)))
  filter_upwards [hΩback,hInitial,hback] with y hω hin hb
  calc
    Ω t y = Ω₀ (Y t y) := hω
    _ = HierarchyVelocitySplitting.density q L N ε μ₀ (Y t y) := hin
    _ = HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t) y := by
      dsimp only [HierarchyVelocitySplitting.density]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j _
      rw [hb k hk j]

theorem canonical_at (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} (hΩ : Flow.ExactTransportOn T Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
    Integrable (fun y : Plane => Ω t y • kernel (x-y)) volume ∧
      Integrable (fun y : Plane => HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t) y • kernel (x-y)) volume ∧
      (∀ k ≤ N, ∀ j, Integrable (fun y : Plane => μ k j t y • kernel (x-y)) volume) ∧
      canonicalVelocity (Ω t) x=canonicalVelocity (HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t)) x ∧
      canonicalVelocity (Ω t) x=HierarchyVelocitySplitting.total q L N ε (fun k j => μ k j t) x := by
  have hΩcur1 := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩ hΩ1 t ht).1
  have hΩcurTop := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩ hΩTop t ht).1
  have hm1 (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) t ht).1
  have hmTop (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (hTop k hk j) t ht).1
  have hTotal := HierarchyVelocitySplitting.canonical_total q L N ε (fun k j => μ k j t) hm1 hmTop x
  have hI := integrable_vorticity_smul_kernel_of_memLp_one_top hΩcur1 hΩcurTop x
  have hEq := density_ae_eq_at q L N ε hflow hΩ μ μ₀ htr hInit t ht
  have hRows : (fun y : Plane => Ω t y • kernel (x-y)) =ᵐ[volume]
      (fun y : Plane => HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t) y • kernel (x-y)) := by
    filter_upwards [hEq] with y hy
    rw [hy]
  have hIDensity := hI.congr hRows
  have hCan : canonicalVelocity (Ω t) x=
      canonicalVelocity (HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j t)) x :=
    integral_congr_ae hRows
  exact ⟨hI,hIDensity,hTotal.1,hCan,hCan.trans hTotal.2⟩

end EulerLean.Patch.TransportedHierarchyIdentification
