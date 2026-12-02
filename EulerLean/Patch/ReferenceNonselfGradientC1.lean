import EulerLean.Patch.ReferenceCanonicalGradientC1
import EulerLean.Patch.NonselfPhysicalGradientC1
import EulerLean.Patch.PhysicalHierarchyGradientC1
import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.CompanionPhysicalGradientC1
import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Patch.HierarchyVelocitySplitting

/-!
# Original full nonself gradient with a continuous coarse reference

Source PDF pp.28--32. The SAME original canonical total and tag transports
first derive actual raw-centroid AC/interior C1 and companion continuity.
An arbitrary continuous reference Z is used only for honest stopped
localization. Each remote tag uses ReferenceCanonicalGradientC1; all
three companions use their genuine separated moving-ball producer.

True current L1 and spatial differentiation identify the actual finite
FULL nonself gradient before its joint C1 and material derivative are
summed. Original Gamma/signs, remote indices and all three companions
remain literal. Every signed D2K row is integrable before the actual
Jacobian identity for EVERY physical direction (1,v). No reference ODE
or derivative, origin-zero reference identification, current norm,
compact tube, assigned jet, quantitative bound or higher-time regularity
is assumed. This does not itself construct a restarted history.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceNonselfGradientC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem gradient_c1_material {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n) {Z : ℝ → Plane}
    (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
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
      (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i, ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    IsOpen (PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))) ∧
      ContDiffOn ℝ 1 (NonselfPhysicalGradientC1.gradient q L N n i ε μ) (PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))) ∧
      ∀ p ∈ PhysicalMovingBallGradientC1.domain T r (centroid (μ n i)), ∀ v : Plane,
        (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        (∀ j ∈ Finset.univ.erase i, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L n*ε j)*μ n j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (NonselfPhysicalGradientC1.gradient q L N n i ε μ) p (1,v) =
          PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p v +
            CompanionPhysicalGradientC1.materialRate (Scales.Gamma q L n) ε (μ n) Ω i p v := by
  let U := PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))
  have hCentroid (j : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (h1 n hnN j) (hc n hnN j) (hμ n hnN j)
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hCentroid j).2.1.continuousOn
  have hComp := CompanionPhysicalGradientC1.gradient_c1_material hT hmargin (Scales.Gamma q L n) ε i
    (fun j => centroid (μ n j)) (hCentroid i).2.1 (hCentroid i).2.2.2.2 (fun j _ => hb j)
    hsep hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n)
    (fun j _ => htr n hnN j) (fun j _ => h1 n hnN j) (fun j _ => hc n hnN j)
    (fun j _ => hμ n hnN j) hCompCarrier
  have hMap (p : ℝ × Plane) (hp : p ∈ U) : p ∈ PhysicalCanonicalGradientC1.domain T L δ n Z := by
    refine ⟨hp.1,?_⟩
    have hl := hlocal p.1 ⟨hp.1.1.le,hp.1.2.le⟩
    have hx := Metric.mem_ball.mp hp.2
    have hbD := Metric.mem_closedBall.mp hl
    have ht := dist_triangle p.2 (centroid (μ n i) p.1) (Z p.1+(Scales.R L n : Plane))
    apply Metric.mem_ball.mpr
    linarith only [hx,hbD,ht,hr]
  let J := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ J) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hnk (k : ℕ) (hk : k ∈ J) : n ≠ k := (Finset.mem_erase.mp hk).1.symm
  have hSingle (k : ℕ) (hk : k ∈ J) (j : Fin 4) :=
    ReferenceCanonicalGradientC1.gradient_c1_material hT hL hδ hδmax (hnk k hk) hr
      (hCentroid i).2.1 (hCentroid i).2.2.2.2 hZ hlocal hflow hΩtr hΩ1 hΩTop
      (htr k (hkN k hk) j) (h1 k (hkN k hk) j) (hc k (hkN k hk) j)
      (hμ k (hkN k hk) j) (fun t ht => hcarrier t ht k (hkN k hk) j)
  let A (p : ℝ × Plane) := ∑ k ∈ J, ∑ j : Fin 4,
    (Scales.Gamma q L k*ε j) • PhysicalMovingBallGradientC1.gradient (μ k j) p
  have hEqR (p : ℝ × Plane) (hp : p ∈ U) : A p=PhysicalHierarchyGradientC1.gradient q L N n ε μ p := by
    have hd (k : ℕ) (hk : k ∈ J) (j : Fin 4) :
        HasFDerivAt (canonicalVelocity (μ k j p.1))
          (fderiv ℝ (canonicalVelocity (μ k j p.1)) p.2) p.2 := by
      have hm := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
        (htr k (hkN k hk) j) (memLp_one_iff_integrable.mpr (h1 k (hkN k hk) j))
        p.1 ⟨hp.1.1.le,hp.1.2.le⟩).1
      have hgap := StoppedHierarchySeparation.active_source_gap hL hδ hδmax (hnk k hk) (Z p.1) p.2
        (Metric.ball_subset_closedBall (hMap p hp).2) (hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩ k (hkN k hk) j)
      exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp hm) aemeasurable_id
        (half_pos ((Scales.R_pos L n).trans_le (le_max_left _ _))) hgap).2.2.differentiableAt.hasFDerivAt
    have heField : HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j p.1) =
        ∑ k ∈ J, ∑ j : Fin 4, (Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j p.1) := by
      funext x
      simp only [HierarchyExteriorFiniteGradient.field,J,Finset.sum_apply,Pi.smul_apply]
    have hD := HasFDerivAt.sum (fun k hk => HasFDerivAt.sum
      (fun j (_ : j ∈ Finset.univ) => (hd k hk j).const_smul (Scales.Gamma q L k*ε j)))
    simpa only [A,PhysicalHierarchyGradientC1.gradient,PhysicalMovingBallGradientC1.gradient,heField] using hD.fderiv.symm
  have hAC : ContDiffOn ℝ 1 A U := ContDiffOn.sum (fun k hk => ContDiffOn.sum
    (fun j (_ : j ∈ Finset.univ) => (hSingle k hk j).2.1.const_smul (Scales.Gamma q L k*ε j)))
  have hRC : ContDiffOn ℝ 1 (PhysicalHierarchyGradientC1.gradient q L N n ε μ) U :=
    hAC.congr (fun p hp => (hEqR p hp).symm)
  have hRemote (p : ℝ × Plane) (hp : p ∈ U) (v : Plane) :
      (∀ k ∈ J, ∀ j : Fin 4, Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
      fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) p (1,v)=
        PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p v := by
    have hRows (k : ℕ) (hk : k ∈ J) (j : Fin 4) :=
      ((hSingle k hk j).2.2 p hp v).1
    have hScaled (k : ℕ) (hk : k ∈ J) (j : Fin 4) : Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume := by
      have he : ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1)) =
          fun y => (Scales.Gamma q L k*ε j) •
            ExteriorMaterialRate.materialDensity (μ k j p.1) p.2 v (canonicalVelocity (Ω p.1)) y := by
        funext y
        simp only [ExteriorMaterialRate.materialDensity,mul_smul]
      rw [he]
      convert! (hRows k hk j).smul (Scales.Gamma q L k*ε j) using 1
    have hD := HasFDerivAt.fun_sum (fun k hk => HasFDerivAt.fun_sum
      (fun j (_ : j ∈ Finset.univ) => (((hSingle k hk j).2.1.contDiffAt
        (hComp.1.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (Scales.Gamma q L k*ε j)))
    have hDA : HasFDerivAt A (∑ k ∈ J, ∑ j : Fin 4, (Scales.Gamma q L k*ε j) •
        fderiv ℝ (PhysicalMovingBallGradientC1.gradient (μ k j)) p) p := hD
    have hDF := hDA.congr_of_eventuallyEq (by
      filter_upwards [hComp.1.mem_nhds hp] with z hz
      exact (hEqR z hz).symm)
    refine ⟨hScaled,?_⟩
    rw [hDF.fderiv]
    simp only [sum_apply,smul_apply,PhysicalHierarchyGradientC1.materialRate,J]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j _
    rw [((hSingle k hk j).2.2 p hp v).2]
    simp only [ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]
  have hEq (p : ℝ × Plane) (hp : p ∈ U) : NonselfPhysicalGradientC1.gradient q L N n i ε μ p =
      PhysicalHierarchyGradientC1.gradient q L N n ε μ p +
        CompanionPhysicalGradientC1.gradient (Scales.Gamma q L n) ε (μ n) i p := by
    have hm (k : ℕ) (hk : k ≤ N) (j : Fin 4) : Integrable (μ k j p.1) volume :=
      memLp_one_iff_integrable.mp (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
        (htr k hk j) (memLp_one_iff_integrable.mpr (h1 k hk j)) p.1 ⟨hp.1.1.le,hp.1.2.le⟩).1
    have hRemD := (HierarchyExteriorSpatialRegularity.field_differentiable_div_curl (q := q) (n := n) hL hδ hδmax ε
      (fun k j => μ k j p.1) (Z p.1) p.2 hm (hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩)
      (Metric.ball_subset_closedBall (hMap p hp).2)).1
    have hTagD (j : Fin 4) (hj : j ∈ Finset.univ.erase i) :
        HasFDerivAt (canonicalVelocity (μ n j p.1))
          (fderiv ℝ (canonicalVelocity (μ n j p.1)) p.2) p.2 := by
      have hGap : ∀ᵐ y ∂(volume : Measure Plane), μ n j p.1 y ≠ 0 → ell-r-s ≤ ‖p.2-y‖ := by
        filter_upwards [hCompCarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩ j hj] with y hy hn
        have hyin : y ∈ Metric.closedBall (centroid (μ n j) p.1) s := by
          by_contra hout
          exact hn (hy hout)
        have htri := dist_triangle4 (centroid (μ n i) p.1) p.2 y (centroid (μ n j) p.1)
        have hxs : dist (centroid (μ n i) p.1) p.2 < r := by simpa only [dist_comm] using Metric.mem_ball.mp hp.2
        have hys := Metric.mem_closedBall.mp hyin
        have hs := hsep p.1 ⟨hp.1.1.le,hp.1.2.le⟩ j hj
        simp only [dist_eq_norm] at htri hxs hys
        linarith only [htri,hxs,hys,hs]
      exact (OffSourceKernelIntegral.hasFDerivAt (hm n hnN j) aemeasurable_id
        (by linarith only [hmargin] : 0 < ell-r-s) hGap).2.2.differentiableAt.hasFDerivAt
    have hCompD := (HasFDerivAt.fun_sum (fun j hj =>
      (hTagD j hj).const_smul (Scales.Gamma q L n*ε j))).differentiableAt.hasFDerivAt
    change fderiv ℝ (fun x => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j p.1) x +
      CompanionPatchAllDerivatives.field (Scales.Gamma q L n) ε (fun j => μ n j p.1) i x) p.2 = _
    exact (hRemD.hasFDerivAt.add hCompD).fderiv
  have hC : ContDiffOn ℝ 1 (NonselfPhysicalGradientC1.gradient q L N n i ε μ) U :=
    (hRC.add hComp.2.1).congr hEq
  refine ⟨hComp.1,hC,?_⟩
  intro p hp v
  have hR := hRemote p hp v
  have hK := hComp.2.2 p hp v
  have hD := ((hRC.contDiffAt (hComp.1.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.add
    (((hComp.2.1.contDiffAt (hComp.1.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt)
  have hActual := hD.congr_of_eventuallyEq (by
    filter_upwards [hComp.1.mem_nhds hp] with z hz
    exact hEq z hz)
  refine ⟨hR.1,hK.1,?_⟩
  rw [hActual.fderiv,add_apply,hR.2,hK.2]

end EulerLean.Patch.ReferenceNonselfGradientC1
