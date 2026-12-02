import EulerLean.Patch.TransportedHierarchyCentroid

/-!
# Current core carriers bound the actual centroid-direction correction

Source PDF pp.32,75, the actual-centroid direction in (4.5)/(7.1).
The genuine original variance integrability and Taylor estimate are
derived FIRST by actual canonical transport and the finite-field Hessian.
Initial probability and the SAME exact transport derive current mass and
positivity. The actual current own-core carrier then gives variance at
most (cstar*d/32)^2 by genuine weighted integral monotonicity. Consequently
the ACTUAL raw-centroid derivative differs from the literal nonself point
value by at most (256/cstar^2)*d/tau=(256/cstar^2)*Gamma/d.
No variance/error/norm oracle, centroid ODE, changed clock, numerical
initial height or relation between different finite histories is assumed.
-/

noncomputable section
namespace EulerLean.Patch.TransportedHierarchyCentroidSpeed
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem correction_bound {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cstar) (hc1 : cstar ≤ 1)
    (hMargin : Scales.h L*cstar/4 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn T (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hsupp : HasCompactSupport (μ₀ k i))
    (hμ : AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l t y=0)
    (hbi : centroid (μ k i) t ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ∈ Finset.univ.erase i,
      cstar*Scales.d q L k ≤ ‖centroid (μ k i) t-centroid (μ k j) t‖)
    (hLocal : ∀ j : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ k j) t) (cstar*Scales.d q L k/32) → μ k j t y=0) :
    Integrable (fun x : Plane => μ k i t x * ‖x-centroid (μ k i) t‖^2) volume ∧
      0 ≤ (∫ x : Plane, μ k i t x * ‖x-centroid (μ k i) t‖^2) ∧
      (∫ x : Plane, μ k i t x * ‖x-centroid (μ k i) t‖^2) ≤ (cstar*Scales.d q L k/32)^2 ∧
      ‖deriv (centroid (μ k i)) t-
          HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) (centroid (μ k i) t)‖ ≤
        (256/cstar^2)*(Scales.d q L k/Scales.tau q L k) ∧
      ‖deriv (centroid (μ k i)) t-
          HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) (centroid (μ k i) t)‖ ≤
        (256/cstar^2)*(Scales.Gamma q L k/Scales.d q L k) := by
  obtain ⟨_,_,_,_,_,_,hVarI,hError⟩ := TransportedHierarchyCentroid.centroid_nonself_at
    hT hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε i hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ t ht Z hcarrier hbi hsep hLocal
  have hProb := ActiveTransportTransfer.properties_of_original_transport
    (hflow.inverse_at t ⟨ht.1.le,ht.2.le⟩) (htr k hkN i t ⟨ht.1.le,ht.2.le⟩)
    (memLp_one_iff_integrable.mp (h1 k hkN i)) (hpos k hkN i)
  have hMass : (∫ x : Plane, μ k i t x)=1 := hProb.2.2.trans (hmass k hkN i)
  have hd : 0 < Scales.d q L k := Scales.d_pos q L k
  have hτ : 0 < Scales.tau q L k := Scales.tau_pos q L k
  have hBound : ∀ᵐ x ∂(volume : Measure Plane),
      μ k i t x*‖x-centroid (μ k i) t‖^2 ≤ μ k i t x*(cstar*Scales.d q L k/32)^2 := by
    filter_upwards [hProb.2.1,hLocal i] with x hx hs
    by_cases hn : x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/32)
    · apply mul_le_mul_of_nonneg_left _ hx
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hn) 2
    · simp only [hs hn,zero_mul,le_refl]
  have hVar : (∫ x : Plane, μ k i t x*‖x-centroid (μ k i) t‖^2) ≤ (cstar*Scales.d q L k/32)^2 := by
    have hh := integral_mono_ae hVarI (hProb.1.mul_const _) hBound
    simpa only [integral_mul_const,hMass,one_mul] using hh
  have hH : 0 ≤ HierarchyCentroidAverage.hessianConstant cstar/(Scales.tau q L k*Scales.d q L k) := by
    dsimp only [HierarchyCentroidAverage.hessianConstant]
    positivity
  have hCoeff : (HierarchyCentroidAverage.hessianConstant cstar/(Scales.tau q L k*Scales.d q L k))*
      (cstar*Scales.d q L k/32)^2=(256/cstar^2)*(Scales.d q L k/Scales.tau q L k) := by
    dsimp only [HierarchyCentroidAverage.hessianConstant]
    norm_num only [Nat.factorial,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one,mul_one]
    field_simp [hc.ne',(Scales.d_pos q L k).ne',(Scales.tau_pos q L k).ne']
    ring
  have hSpeed := hError.trans ((mul_le_mul_of_nonneg_left hVar hH).trans_eq hCoeff)
  have hClock : Scales.d q L k/Scales.tau q L k=Scales.Gamma q L k/Scales.d q L k := by
    rw [Scales.tau]
    field_simp [(Scales.d_pos q L k).ne',(Scales.Gamma_pos q L k).ne']
  refine ⟨hVarI,integral_nonneg_of_ae (hProb.2.1.mono fun x hx => mul_nonneg hx (sq_nonneg _)),
    hVar,hSpeed,?_⟩
  simpa only [hClock] using hSpeed

end EulerLean.Patch.TransportedHierarchyCentroidSpeed
