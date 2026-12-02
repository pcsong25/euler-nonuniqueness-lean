import EulerLean.Patch.StoppedCanonicalGradientC1
import EulerLean.Patch.HierarchyExteriorOperatorTransport

/-!
# Actual finite exterior gradient C1 along the stopped observer

Source PDF pp.30--32. The SAME original canonical RLF transports all four
tags at every index through the inclusive cutoff. Current stopped carriers
construct the active compact tubes, and initial total L1/L-infinity data
derive velocity continuity. Every component's genuine transport FTC and
continuous rate give its EVERY-interior-time derivative.

Original off-source kernel differentiation proves the actual spatial
gradient equals the finite signed sum BEFORE transporting the component
C1 and derivative statements to that gradient. No prescribed matrix law,
current partition, incoming tube/rate/velocity continuity or time jet is
assumed. The rate still uses the original canonical total vorticity; its
initial signed-partition identification is a separate proved consumer.
This does not construct the stopped geometry or assert time-infinity.
-/

noncomputable section
namespace EulerLean.Patch.StoppedHierarchyGradientC1
open Set MeasureTheory Euler OffSourceGradientOperatorTransport
open scoped ENNReal Topology

theorem gradient_c1 {T L δ : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (q : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    {a Z : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T)
    (ha1 : ContDiffOn ℝ 1 a (Ioo 0 T)) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hobs : ∀ t ∈ Icc (0 : ℝ) T, a t ∈ Metric.closedBall
      (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0) :
    ContDiffOn ℝ 1 (HierarchyExteriorOperatorTransport.gradient q L N n ε μ a) (Ioo 0 T) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt
        (HierarchyExteriorOperatorTransport.gradient q L N n ε μ a)
        (HierarchyExteriorOperatorTransport.rate q L N n ε μ a
          (fun s => canonicalVelocity (Ω s)) t) t := by
  let s : Finset ℕ := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ s) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hnk (k : ℕ) (hk : k ∈ s) : n ≠ k := (Finset.mem_erase.mp hk).1.symm
  have hSingle (k : ℕ) (hk : k ∈ s) (j : Fin 4) :=
    StoppedCanonicalGradientC1.gradient_c1 hT hL hδ hδmax (hnk k hk) ha ha1 hZ hobs
      hflow hΩtr hΩ1 hΩTop (htr k (hkN k hk) j) (h1 k (hkN k hk) j)
      (hc k (hkN k hk) j) (hμ k (hkN k hk) j)
      (fun t ht => hcarrier t ht k (hkN k hk) j)
  let G (k : ℕ) (j : Fin 4) (t : ℝ) : Plane →L[ℝ] Plane :=
    (Scales.Gamma q L k * ε j) • fderiv ℝ (canonicalVelocity (μ k j t)) (a t)
  let F (t : ℝ) := ∑ k ∈ s, ∑ j : Fin 4, G k j t
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      F t=HierarchyExteriorOperatorTransport.gradient q L N n ε μ a t := by
    have hd (k : ℕ) (hk : k ∈ s) (j : Fin 4) :
        HasFDerivAt (canonicalVelocity (μ k j t))
          (fderiv ℝ (canonicalVelocity (μ k j t)) (a t)) (a t) := by
      have hm := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
        (htr k (hkN k hk) j) (memLp_one_iff_integrable.mpr (h1 k (hkN k hk) j)) t ht).1
      have hell : 0 < max (Scales.R L n) (Scales.R L k) :=
        (Scales.R_pos L n).trans_le (le_max_left _ _)
      have hgap := StoppedHierarchySeparation.active_source_gap hL hδ hδmax (hnk k hk)
        (Z t) (a t) (hobs t ht) (hcarrier t ht k (hkN k hk) j)
      exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp hm)
        aemeasurable_id (half_pos hell) hgap).2.2.differentiableAt.hasFDerivAt
    have he : HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t) =
        ∑ k ∈ s, ∑ j : Fin 4, (Scales.Gamma q L k * ε j) • canonicalVelocity (μ k j t) := by
      funext x
      simp only [HierarchyExteriorFiniteGradient.field,s,Finset.sum_apply,Pi.smul_apply]
    have hD := HasFDerivAt.sum (fun k hk => HasFDerivAt.sum
      (fun j (_ : j ∈ Finset.univ) => (hd k hk j).const_smul (Scales.Gamma q L k * ε j)))
    simpa only [HierarchyExteriorOperatorTransport.gradient,he,F,G] using hD.fderiv.symm
  have hC : ContDiffOn ℝ 1 F (Ioo 0 T) := by
    exact ContDiffOn.sum (fun k hk => ContDiffOn.sum
      (fun j (_ : j ∈ Finset.univ) => ((hSingle k hk j).2.2).const_smul (Scales.Gamma q L k * ε j)))
  refine ⟨hC.congr (fun t ht => (hEq t ⟨ht.1.le,ht.2.le⟩).symm),?_⟩
  intro t ht
  have hD := HasDerivAt.sum (fun k hk => HasDerivAt.sum
    (fun j (_ : j ∈ Finset.univ) => ((hSingle k hk j).2.1 t ht).const_smul (Scales.Gamma q L k * ε j)))
  have hFD : HasDerivAt F
      (HierarchyExteriorOperatorTransport.rate q L N n ε μ a (fun r => canonicalVelocity (Ω r)) t) t := by
    convert! hD using 1
    funext r
    simp only [F,G,Finset.sum_apply,Pi.smul_apply]
  apply hFD.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact (hEq r hr).symm

end EulerLean.Patch.StoppedHierarchyGradientC1
