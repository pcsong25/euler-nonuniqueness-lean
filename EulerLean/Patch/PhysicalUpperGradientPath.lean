import EulerLean.Patch.HierarchyNormalizedRemoteSplit
import EulerLean.Patch.OffSourceGradientContinuity
import EulerLean.Patch.StoppedHierarchyOffsetTube
import EulerLean.Euler.RegularFlowStrongTransport

/-! Printed pp. 43–45 and 58. Continuity of the original physical tail
derivative along an observer on a closed stopped interval. The time map
allows the original interval to start at a positive receiver entrance. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PhysicalUpperGradientPath
open Set MeasureTheory Euler
open scoped ENNReal Topology

theorem continuous_upper {T S q L δ : ℝ} {N n k : ℕ} (hnk : n ≤ k)
    (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    {w F Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T w F Y)
    (signs : Fin 4 → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ j ≤ N, ∀ i, Flow.ExactTransportOn T (μ j i) (μ₀ j i) F)
    (h1 : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0:ℝ) S)) (ht : MapsTo f (Icc 0 S) (Icc 0 T))
    (Z X : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0:ℝ) S)) (hX : ContinuousOn X (Icc (0:ℝ) S))
    (hobs : ∀ s ∈ Icc (0:ℝ) S, X s ∈ Metric.closedBall (Z s+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hcar : ∀ s ∈ Icc (0:ℝ) S, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z s+(Scales.R L j:Plane)) (δ*Scales.R L j) → μ j i (f s) y = 0) :
    let U := HierarchyNormalizedRemoteSplit.upper q L N k signs μ
    (∀ s ∈ Icc (0:ℝ) S, HasFDerivAt (U (f s)) (fderiv ℝ (U (f s)) (X s)) (X s)) ∧
    ContinuousOn (fun s => fderiv ℝ (U (f s)) (X s)) (Icc (0:ℝ) S) := by
  dsimp only
  let I := Icc (0:ℝ) S
  let J := Finset.Ico (k+1) (N+1)
  let A (j : ℕ) (i : Fin 4) (s : I) := fderiv ℝ (canonicalVelocity (μ j i (f s))) (X s)
  have hfc : Continuous (fun s : I => (⟨f s,ht s.property⟩ : Icc (0:ℝ) T)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  have hxc : Continuous (fun s : I => X s) := continuousOn_iff_continuous_domRestrict.mp hX
  have hSingle (j : ℕ) (hj : j ∈ J) (i : Fin 4) :
      (∀ s : I, HasFDerivAt (canonicalVelocity (μ j i (f s))) (A j i s) (X s)) ∧
      Continuous (A j i) := by
    have hjN := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
    have hnj : n ≠ j := Nat.ne_of_lt (lt_of_le_of_lt hnk (Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1))
    obtain ⟨K,hK,hGap,hTube⟩ := StoppedHierarchyOffsetTube.exists_compact_offset_tube hL hδ hδmax
      hnj hZ (fun s hs => hcar s hs j hjN i)
    have hActive (s : I) : ∀ᵐ y ∂(volume : Measure Plane), μ j i (f s) y ≠ 0 → (X s,y) ∈ K := by
      let c := Z s+(Scales.R L n:Plane)
      have hz : X s-c ∈ Metric.closedBall (0:Plane) (2*δ*Scales.R L n) := by
        simpa only [c,Metric.mem_closedBall,dist_eq_norm,sub_zero] using hobs s s.property
      have heq : c+(X s-c) = X s := by abel
      have hh : ∀ᵐ y ∂(volume : Measure Plane), μ j i (f s) y ≠ 0 → (c+(X s-c),y) ∈ K :=
        hTube s s.property (X s-c) hz
      simpa only [heq] using hh
    have hm (s : I) : MemLp (μ j i (f s)) 1 volume :=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hjN i) (h1 j hjN i) _ (ht s.property)).1
    have hmc : Continuous (fun s : I => (hm s).toLp (μ j i (f s))) :=
      (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow (htr j hjN i) (h1 j hjN i)).comp hfc
    refine ⟨?_,(OffSourceGradientContinuity.continuous_gradient hK hGap
      (fun s : I => μ j i (f s)) hm hmc (fun s : I => X s) hxc hActive).2⟩
    obtain ⟨a,ha,hGapK⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hGap
    intro s
    have h := OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hm s))
      aemeasurable_id ha ((hActive s).mono fun y hy hn => hGapK (X s,y) (hy hn))
    exact h.2.2.differentiableAt.hasFDerivAt
  let D (s : I) := ∑ j ∈ J, ∑ i : Fin 4, (Scales.Gamma q L j*signs i) • A j i s
  have hd (s : I) : HasFDerivAt (HierarchyNormalizedRemoteSplit.upper q L N k signs μ (f s)) (D s) (X s) :=
    HasFDerivAt.fun_sum (fun j hj => HasFDerivAt.fun_sum (fun i _ =>
      ((hSingle j hj i).1 s).const_smul (Scales.Gamma q L j*signs i)))
  have hdc : Continuous D := continuous_finsetSum J (fun j hj => continuous_finsetSum Finset.univ
    (fun i _ => ((hSingle j hj i).2).const_smul (Scales.Gamma q L j*signs i)))
  exact ⟨fun s hs => (hd ⟨s,hs⟩).differentiableAt.hasFDerivAt,
    continuousOn_iff_continuous_domRestrict.mpr (hdc.congr fun s => (hd s).fderiv.symm)⟩

end EulerLean.Patch.PhysicalUpperGradientPath
