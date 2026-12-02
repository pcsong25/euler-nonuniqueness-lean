import EulerLean.Patch.PhysicalHierarchyGradientC1
import EulerLean.Patch.CompanionPhysicalGradientC1
import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Patch.HierarchyVelocitySplitting

/-!
# The actual full nonself gradient and its physical material identity

Source PDF p.32, the field excluding one observed core in (4.5).
The LITERAL field includes all remote indices and all three same-index
canonical companion patches. Genuine spatial differentiability precedes
the gradient split; joint C1 and the original signed material identities
are then summed on the SAME receiving centroid ball and physical clock.

Actual current configuration/companion carriers and center separations
are honest geometric inputs. Initial transport supplies current L1.
No derivative, compact tube, velocity continuity, quantitative material
bound, prescribed centroid ODE or higher-time regularity is assumed.
-/

noncomputable section
namespace EulerLean.Patch.NonselfPhysicalGradientC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def gradient (q L : ℝ) (N n : ℕ) (i : Fin 4) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1)) p.2

theorem gradient_c1_material {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n) {Z : ℝ → Plane}
    (hZ : AbsolutelyContinuousOnInterval Z 0 T) (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    (b : Fin 4 → ℝ → Plane) (hbi : AbsolutelyContinuousOnInterval (b i) 0 T)
    (hbi1 : ContDiffOn ℝ 1 (b i) (Ioo 0 T))
    (hb : ∀ j ∈ Finset.univ.erase i, ContinuousOn (b j) (Icc (0 : ℝ) T))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, b i t ∈ Metric.closedBall
      (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i, ell ≤ ‖b i t-b j t‖)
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
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (b j t) s → μ n j t y=0) :
    IsOpen (PhysicalMovingBallGradientC1.domain T r (b i)) ∧
      ContDiffOn ℝ 1 (gradient q L N n i ε μ) (PhysicalMovingBallGradientC1.domain T r (b i)) ∧
      ∀ p ∈ PhysicalMovingBallGradientC1.domain T r (b i), ∀ v : Plane,
        (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        (∀ j ∈ Finset.univ.erase i, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L n*ε j)*μ n j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (gradient q L N n i ε μ) p (1,v) =
          PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p v +
            CompanionPhysicalGradientC1.materialRate (Scales.Gamma q L n) ε (μ n) Ω i p v := by
  let U := PhysicalMovingBallGradientC1.domain T r (b i)
  have hRemote := PhysicalHierarchyGradientC1.gradient_c1_material hT hL hδ hδmax q N n ε
    hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hcarrier
  have hComp := CompanionPhysicalGradientC1.gradient_c1_material hT hmargin (Scales.Gamma q L n) ε i b
    hbi hbi1 hb hsep hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n)
    (fun j _ => htr n hnN j) (fun j _ => h1 n hnN j) (fun j _ => hc n hnN j)
    (fun j _ => hμ n hnN j) hCompCarrier
  have hMap (p : ℝ × Plane) (hp : p ∈ U) : p ∈ PhysicalCanonicalGradientC1.domain T L δ n Z := by
    refine ⟨hp.1,?_⟩
    have hl := hlocal p.1 ⟨hp.1.1.le,hp.1.2.le⟩
    have hx := Metric.mem_ball.mp hp.2
    have hbD := Metric.mem_closedBall.mp hl
    have ht := dist_triangle p.2 (b i p.1) (Z p.1+(Scales.R L n : Plane))
    apply Metric.mem_ball.mpr
    linarith only [hx,hbD,ht,hr]
  have hRC : ContDiffOn ℝ 1 (PhysicalHierarchyGradientC1.gradient q L N n ε μ) U :=
    hRemote.2.1.mono hMap
  have hEq (p : ℝ × Plane) (hp : p ∈ U) : gradient q L N n i ε μ p =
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
        have hyin : y ∈ Metric.closedBall (b j p.1) s := by
          by_contra hout
          exact hn (hy hout)
        have htri := dist_triangle4 (b i p.1) p.2 y (b j p.1)
        have hxs : dist (b i p.1) p.2 < r := by simpa only [dist_comm] using Metric.mem_ball.mp hp.2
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
  have hC : ContDiffOn ℝ 1 (gradient q L N n i ε μ) U :=
    (hRC.add hComp.2.1).congr hEq
  refine ⟨hComp.1,hC,?_⟩
  intro p hp v
  have hR := hRemote.2.2 p (hMap p hp) v
  have hK := hComp.2.2 p hp v
  have hD := ((hRC.contDiffAt (hComp.1.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.add
    (((hComp.2.1.contDiffAt (hComp.1.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt)
  have hActual := hD.congr_of_eventuallyEq (by
    filter_upwards [hComp.1.mem_nhds hp] with z hz
    exact hEq z hz)
  refine ⟨hR.1,hK.1,?_⟩
  rw [hActual.fderiv,add_apply,hR.2,hK.2]

end EulerLean.Patch.NonselfPhysicalGradientC1
