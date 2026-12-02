import EulerLean.Patch.NonselfGradientMixedDerivatives

/-!
# ORIGINAL nonself spatial div/curl at EVERY closed time and receiver

Source PDF pp.30--32, the closed spatial input for the exterior
stream/contour consumer. SAME original canonical RLF and tag transports
derive true current L1. Actual stopped configuration and companion
geometry construct ONE compact active off-pole tube per original tag.
Original kernel/DK rows and true spatial FD precede exact finite signed
HasFD and the actual divergence/curl CLM sum. EVERY remote tag and ALL
THREE companions remain; ONLY the observed patch is excluded. No extra
Top height, analytic/jet/norm certificate or time derivative is assumed.
-/

noncomputable section
namespace EulerLean.Patch.NonselfClosedDivCurl
open Set Filter MeasureTheory Euler TransportMoment Euler.PlanarDivCurl Euler.PlanarConvection
open scoped ENNReal Topology

theorem differentiable_div_curl {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ n i) t) r,
      let V := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j t)
      DifferentiableAt ℝ V x ∧ divergenceMap (fderiv ℝ V x)=0 ∧ curlMap (fderiv ℝ V x)=0 := by
  have hCentroid (j : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (h1 n hnN j) (hc n hnN j) (hμ n hnN j)
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hCentroid j).2.1.continuousOn
  have hRef := TransportedCanonicalReference.bounds (q := 3)
    (M := (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop (by simp)
  have hTubes := NonselfGradientMixedDerivatives.exists_tag_tubes hL hδ hδmax hmargin i hr
    hRef.1.continuous.continuousOn (fun j => centroid (μ n j)) hb hlocal hsep μ hcarrier hCompCarrier
  intro t ht x hx
  have hCurrent (k : ℕ) (hk : k ≤ N) (j : Fin 4) : Integrable (μ k j t) volume :=
    memLp_one_iff_integrable.mp (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
      (htr k hk j) (memLp_one_iff_integrable.mpr (h1 k hk j)) t ht).1
  have hSource (k : ℕ) (hk : k ≤ N) (j : Fin 4) (hne : k ≠ n ∨ j ≠ i) :
      Integrable (fun y : Plane => μ k j t y • kernel (x-y)) volume ∧
      Integrable (fun y : Plane => μ k j t y • fderiv ℝ kernel (x-y)) volume ∧
      HasFDerivAt (canonicalVelocity (μ k j t)) (fderiv ℝ (canonicalVelocity (μ k j t)) x) x ∧
      divergenceMap (fderiv ℝ (canonicalVelocity (μ k j t)) x)=0 ∧
      curlMap (fderiv ℝ (canonicalVelocity (μ k j t)) x)=0 := by
    obtain ⟨K,hK,hgap,hTube⟩ := hTubes k hk j hne
    obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
    have hsep := (hTube t ht x hx).mono (fun y hy hn => hKd (x,y) (hy hn))
    have hRows := OffSourceKernelIntegral.fderiv_eq_integral (hCurrent k hk j) aemeasurable_id hd hsep
    have hDC := OffSourceKernelDivCurl.hasFDerivAt_div_curl (hCurrent k hk j) aemeasurable_id hd hsep
    simp only [id_eq] at hRows hDC
    exact ⟨hDC.1,hRows.1,hDC.2.1.differentiableAt.hasFDerivAt,hDC.2.2.1,hDC.2.2.2⟩
  let J := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ J) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hkn (k : ℕ) (hk : k ∈ J) : k ≠ n := (Finset.mem_erase.mp hk).1
  have hD := (HasFDerivAt.fun_sum (fun k hk => HasFDerivAt.fun_sum
    (fun j (_ : j ∈ Finset.univ) => (hSource k (hkN k hk) j (Or.inl (hkn k hk))).2.2.1.const_smul
      (Scales.Gamma q L k*ε j)))).add
    (HasFDerivAt.fun_sum (fun (j : Fin 4) (hj : j ∈ Finset.univ.erase i) =>
      (hSource n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).2.2.1.const_smul (Scales.Gamma q L n*ε j)))
  have hActualD : HasFDerivAt (HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j t))
      ((∑ k ∈ J, ∑ j : Fin 4, (Scales.Gamma q L k*ε j) • fderiv ℝ (canonicalVelocity (μ k j t)) x)+
        ∑ j ∈ Finset.univ.erase i, (Scales.Gamma q L n*ε j) • fderiv ℝ (canonicalVelocity (μ n j t)) x) x := hD
  have hZero (A : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
      (hA : ∀ k ≤ N, ∀ j : Fin 4, k ≠ n ∨ j ≠ i →
        A (fderiv ℝ (canonicalVelocity (μ k j t)) x)=0) :
      A (fderiv ℝ (HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j t)) x)=0 := by
    rw [hActualD.fderiv,map_add]
    have hRemote : A (∑ k ∈ J, ∑ j : Fin 4,
        (Scales.Gamma q L k*ε j) • fderiv ℝ (canonicalVelocity (μ k j t)) x)=0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul,hA k (hkN k hk) j (Or.inl (hkn k hk)),smul_zero]
    have hComp : A (∑ j ∈ Finset.univ.erase i,
        (Scales.Gamma q L n*ε j) • fderiv ℝ (canonicalVelocity (μ n j t)) x)=0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [map_smul,hA n hnN j (Or.inr (Finset.mem_erase.mp hj).1),smul_zero]
    rw [hRemote,hComp,add_zero]
  exact ⟨hActualD.differentiableAt,hZero divergenceMap (fun k hk j hne => (hSource k hk j hne).2.2.2.1),
    hZero curlMap (fun k hk j hne => (hSource k hk j hne).2.2.2.2)⟩

end EulerLean.Patch.NonselfClosedDivCurl
