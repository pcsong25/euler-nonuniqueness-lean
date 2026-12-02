import EulerLean.Patch.TransportedHierarchyCentroidSpeed
import EulerLean.Patch.HierarchyReferenceVelocityDifference
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.SeparatedCanonicalSpeed

/-!
# Actual centroid drift relative to the common canonical reference velocity

Source printed32--34,56. Original total/tag transport, initial probability
and current macro/core/separation geometry derive every actual current
probability and first moment before centroid localization and jets.
Three companions remain in the nonself field. Their honest active gaps
and the exact endpoint comparison give the original speed Gamma_k/d_k,
without a self-core inverse-radius cost or an assumed centroid ODE.
No small shape chart, current moment cap, phase or future stop is input.
The query translation Z is fixed only in space. A later application at
the SAME canonical reference cancels its velocity between two means.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyCentroidReferenceDriftC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem at_time {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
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
    (hsep : ∀ j ∈ Finset.univ.erase i,
      cstar*Scales.d q L k ≤ ‖centroid (μ k i) t-centroid (μ k j) t‖)
    (hLocal : ∀ j : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ k j) t) (cstar*Scales.d q L k/32) → μ k j t y=0) :
    Integrable (μ k i t) volume ∧
    (∀ᵐy∂(volume:Measure Plane),0≤μ k i t y) ∧ (∫y:Plane,μ k i t y)=1 ∧
    Integrable (fun y:Plane=>μ k i t y • y) volume ∧
    centroid (μ k i) t∈Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k) ∧
    Integrable (fun y:Plane=>μ k i t y • canonicalVelocity (Ω t) y) volume ∧
    AbsolutelyContinuousOnInterval (centroid (μ k i)) 0 T ∧
    ContDiffOn ℝ 1 (centroid (μ k i)) (Ioo 0 T) ∧
    HasDerivAt (centroid (μ k i)) (centroidRate (μ k i) (fun s=>canonicalVelocity (Ω s)) t) t ∧
    ‖deriv (centroid (μ k i)) t-canonicalVelocity (Ω t) Z‖≤
      136*Scales.h L^Scales.beta q*Scales.R L k+
        (256/cstar^2+8/cstar)*(Scales.Gamma q L k/Scales.d q L k) := by
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  have hProb (j:ℕ) (hj:j≤N) (l:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj l t htC) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
  have hMass (j:ℕ) (hj:j≤N) (l:Fin 4):(∫y:Plane,μ j l t y)=1:=
    (hProb j hj l).2.2.trans (hmass j hj l)
  have hCurrentTop (l:Fin 4):MemLp (μ k l t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hkN l) (hTop k hkN l) t htC).1
  have hCent:=SourceProbabilityCentroidBall.centroid_mem_closedBall
    (memLp_one_iff_integrable.mpr (hProb k hkN i).1) (hCurrentTop i) (hProb k hkN i).2.1
    (hMass k hkN i) (mul_nonneg hδ (Scales.R_pos L k).le) (hcarrier k hkN i)
  have hbi:centroid (μ k i) t∈Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k):=hCent.2.2
  have hCorrection:=TransportedHierarchyCentroidSpeed.correction_bound
    hT hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε i hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ t ht Z hcarrier hbi hsep hLocal
  have hActual:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr k hkN i)
    (memLp_one_iff_integrable.mp (h1 k hkN i)) hsupp hμ
  let r:=cstar*Scales.d q L k/2
  have hr : 0 < r := div_pos (mul_pos hc (Scales.d_pos q L k)) (by norm_num)
  have hGap (j:Fin 4) (hj:j∈Finset.univ.erase i):
      ∀ᵐ y ∂(volume : Measure Plane), μ k j t y ≠ 0 → r ≤ ‖centroid (μ k i) t-y‖ := by
    filter_upwards [hLocal j] with y hy hne
    have hyB:y∈Metric.closedBall (centroid (μ k j) t) (cstar*Scales.d q L k/32):=by
      by_contra hout
      exact hne (hy hout)
    have hd:=hsep j hj
    have hb:=Metric.mem_closedBall.mp hyB
    have htri:=norm_sub_le_norm_sub_add_norm_sub (centroid (μ k i) t) y (centroid (μ k j) t)
    dsimp only [r]
    have hp:=mul_pos hc (Scales.d_pos q L k)
    rw [dist_eq_norm] at hb
    linarith only [hd,hb,htri,hp]
  have hInternal:=SeparatedCanonicalSpeed.four_component_bound (Finset.univ.erase i) ε hε
    (fun j=>μ k j t) (Scales.Gamma_pos q L k).le hr (centroid (μ k i) t)
    (fun j _=>(hProb k hkN j).1) (fun j _=>(hProb k hkN j).2.1)
    (fun j _=>hMass k hkN j) hGap
  have hInternalBound:‖∑j∈Finset.univ.erase i,(Scales.Gamma q L k*ε j) •
      canonicalVelocity (μ k j t) (centroid (μ k i) t)‖≤
      (8/cstar)*(Scales.Gamma q L k/Scales.d q L k):=
    hInternal.2.trans_eq (by dsimp only [r];field_simp [hc.ne',(Scales.d_pos q L k).ne'];ring)
  have hRemote:=HierarchyReferenceVelocityDifference.transported_bound hq hL hScale hδ hδmax hkN
    ε hε hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass t htC Z (centroid (μ k i) t) hcarrier
    (Metric.closedBall_subset_closedBall (by
      have hp:=mul_nonneg hδ (Scales.R_pos L k).le
      linarith only [hp]) hbi)
  have hRemoteEq:=HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hkN ε
    hflow hΩtr μ μ₀ htr hInit h1 hTop t htC (centroid (μ k i) t)
  have hPoint:‖HierarchyVelocitySplitting.nonself q L N k i ε (fun j l=>μ j l t)
      (centroid (μ k i) t)-canonicalVelocity (Ω t) Z‖≤
      136*Scales.h L^Scales.beta q*Scales.R L k+
        (8/cstar)*(Scales.Gamma q L k/Scales.d q L k):=by
    have he:=hRemote.2.2
    rw [hRemoteEq.2.2] at he
    dsimp only [HierarchyVelocitySplitting.nonself]
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add he hInternalBound)
  refine ⟨(hProb k hkN i).1,(hProb k hkN i).2.1,hMass k hkN i,hCent.1,hbi,
    hActual.2.2.1 t htC,hActual.2.1,hActual.2.2.2.2,hActual.2.2.2.1 t ht,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (deriv (centroid (μ k i)) t)
    (HierarchyVelocitySplitting.nonself q L N k i ε (fun j l=>μ j l t) (centroid (μ k i) t))
    (canonicalVelocity (Ω t) Z)).trans ((add_le_add hCorrection.2.2.2.2 hPoint).trans_eq (by ring))

end EulerLean.Patch.HierarchyCentroidReferenceDriftC1
