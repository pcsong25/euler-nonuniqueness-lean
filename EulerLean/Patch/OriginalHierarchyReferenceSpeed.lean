import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.TransportedCanonicalReference
import EulerLean.Patch.StoppedHierarchySeparation
import EulerLean.Patch.SeparatedCanonicalSpeed
import EulerLean.Scales.ExteriorHierarchySums

/-! The physical translating trajectory in Proposition 4.5. Summing the
actual four component velocities on the original enclosing disks gives
a speed of order h^β in both the quiet and triggered histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalHierarchyReferenceSpeed
open Set Filter MeasureTheory Euler Scales
open scoped ENNReal

/-- The reference is the global pointwise representative starting at the
origin. Its derivative, including at the endpoints of the physical slab,
uses the same finite total velocity as the transported hierarchy. -/
theorem at_time {q L δ T : ℝ} {N : ℕ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hScale : Real.log 2≤3*alpha q*L) (hδ : 0≤δ) (hδmax : δ≤1/64) (hT : 0<T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hF : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn T Ω Ω₀ X) (h1 : MemLp Ω₀ 1 volume) (hTop : MemLp Ω₀ ⊤ volume)
    (ε : Fin 4→ℝ) (hε : ∀ i,|ε i|=1) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (hTr : ∀ k≤N,∀ i,Flow.ExactTransportOn T (μ k i) (μ₀ k i) X)
    (hPartition : Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (hOne : ∀ k≤N,∀ i,MemLp (μ₀ k i) 1 volume) (hInf : ∀ k≤N,∀ i,MemLp (μ₀ k i) ⊤ volume)
    (hPos : ∀ k≤N,∀ i,∀ᵐ y∂(volume:Measure Plane),0≤μ₀ k i y)
    (hMass : ∀ k≤N,∀ i,(∫ y:Plane,μ₀ k i y)=1) (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
    let Z := TransportedCanonicalReference.reference T Ω
    (∀ k≤N,∀ i,∀ᵐ y∂(volume:Measure Plane),y∉Metric.closedBall (Z t+(R L k:Plane)) (δ*R L k) → μ k i t y=0) →
    HasDerivAt Z (canonicalVelocity (Ω t) (Z t)) t ∧
      ‖deriv Z t‖≤8*(∑ k∈Finset.range (N+1),Gamma q L k/R L k) ∧ ‖deriv Z t‖≤32*h L^beta q := by
  let Z := TransportedCanonicalReference.reference T Ω
  dsimp only
  intro hCar
  have hJet := ((TransportedCanonicalReference.bounds (q:=(3:ℝ)) hT (by norm_num) hF hΩ h1 hTop le_rfl).2.2.2 t ht).1
  have hCanonical := TransportedHierarchyIdentification.canonical_at q L N ε hF hΩ h1 hTop μ μ₀ hTr hPartition hOne hInf t ht (Z t)
  have hBlock (k:ℕ) (hk:k≤N) : ‖HierarchyVelocitySplitting.configuration q L ε (fun j i=>μ j i t) k (Z t)‖≤8*(Gamma q L k/R L k) := by
    have hp (i:Fin 4) := ActiveTransportTransfer.properties_of_original_transport (hF.inverse_at t ht)
      (hTr k hk i t ht) (memLp_one_iff_integrable.mp (hOne k hk i)) (hPos k hk i)
    have hGap (i:Fin 4) : ∀ᵐ y∂(volume:Measure Plane),μ k i t y≠0 → R L k/2≤‖Z t-y‖ := by
      filter_upwards [hCar k hk i] with y hy hn
      have hIn : y∈Metric.closedBall (Z t+(R L k:Plane)) (δ*R L k) := by_contra fun he=>hn (hy he)
      have hWide : δ*R L k≤2*δ*R L k := by nlinarith only [mul_nonneg hδ (R_pos L k).le]
      have hg := StoppedHierarchySeparation.ordered_ball_gap hδ hδmax (R_pos L k).le (S:=0) le_rfl
        (by positivity [R_pos L k]) (Z t) y (Z t) (Metric.closedBall_subset_closedBall hWide hIn) (by simp)
      simpa only [norm_sub_rev y (Z t)] using hg
    have hBlock := (SeparatedCanonicalSpeed.four_component_bound Finset.univ ε hε (fun i=>μ k i t)
      (Gamma_pos q L k).le (half_pos (R_pos L k)) (Z t) (fun i _=>(hp i).1) (fun i _=>(hp i).2.1)
      (fun i _=>(hp i).2.2.trans (hMass k hk i)) (fun i _=>hGap i)).2
    exact hBlock.trans_eq (by ring)
  have hFirst : ‖deriv Z t‖≤8*(∑ k∈Finset.range (N+1),Gamma q L k/R L k) := by
    rw [hJet.deriv,hCanonical.2.2.2.2,Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk=>hBlock k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have hSums : (∑ k∈Finset.range (N+1),Gamma q L k/R L k)≤4*h L^beta q := by
    apply le_trans (b:=∑ k∈Finset.range (N+1),Gamma q L k/R L k^2)
    · apply Finset.sum_le_sum
      intro k _
      have hr : R L k≤1 := by
        simpa only [Real.rpow_one] using ExteriorHierarchySums.radius_power_le_one
          (L_pos_of_log_eight_le hL).le (show (0:ℝ)≤1 by norm_num) k
      exact div_le_div_of_nonneg_left (Gamma_pos q L k).le (sq_pos_of_pos (R_pos L k))
        (by simpa only [pow_two] using mul_le_of_le_one_right (R_pos L k).le hr)
    · simpa only [Finset.range_zero,Finset.sum_empty,add_zero] using ExteriorHierarchySums.gradient_mass_sum_le hq hL hScale (N+1) 0
  exact ⟨hJet,hFirst,hFirst.trans (by linarith only [hSums])⟩

end EulerLean.Patch.OriginalHierarchyReferenceSpeed
