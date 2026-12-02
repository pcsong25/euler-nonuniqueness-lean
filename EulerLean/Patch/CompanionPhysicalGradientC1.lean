import EulerLean.Patch.PhysicalMovingBallGradientC1
import EulerLean.Patch.CompanionPatchAllDerivatives

/-!
# Actual physical gradient and material identity for all three companions

Source PDF pp.30--32, the same-index companion part of (4.5). Every one
of the three genuine canonical companion fields retains its original
Gamma*epsilon coefficient. Actual center paths/carriers and a strict
geometric margin derive all compact active tubes. Current L1 and original
off-source differentiation identify the ACTUAL spatial derivative of the
literal companion field before finite C1/material calculus is applied.
All ORIGINAL signed material rows are integrable before the actual joint
Jacobian identity. No centroid ODE, supplied derivative/tube/norm, point
vortex replacement or higher time regularity is assumed or asserted.
-/

noncomputable section
namespace EulerLean.Patch.CompanionPhysicalGradientC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def gradient (Γ : ℝ) (ε : Fin 4 → ℝ) (μ : Fin 4 → ℝ → Plane → ℝ)
    (i : Fin 4) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (CompanionPatchAllDerivatives.field Γ ε (fun j => μ j p.1) i) p.2

def materialRate (Γ : ℝ) (ε : Fin 4 → ℝ) (μ : Fin 4 → ℝ → Plane → ℝ)
    (Ω : ℝ → Plane → ℝ) (i : Fin 4) (p : ℝ × Plane) (v : Plane) : Plane →L[ℝ] Plane :=
  ∑ j ∈ Finset.univ.erase i, ∫ y : Plane, ExteriorMaterialRate.materialDensity
    (fun z => (Γ*ε j)*μ j p.1 z) p.2 v (canonicalVelocity (Ω p.1)) y

theorem gradient_c1_material {T r s ell : ℝ} (hT : 0 < T) (hmargin : r+s < ell)
    (Γ : ℝ) (ε : Fin 4 → ℝ) (i : Fin 4) (b : Fin 4 → ℝ → Plane)
    (hbi : AbsolutelyContinuousOnInterval (b i) 0 T)
    (hbi1 : ContDiffOn ℝ 1 (b i) (Ioo 0 T))
    (hb : ∀ j ∈ Finset.univ.erase i, ContinuousOn (b j) (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i, ell ≤ ‖b i t-b j t‖)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 4 → Plane → ℝ)
    (htr : ∀ j ∈ Finset.univ.erase i, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀ j ∈ Finset.univ.erase i, Integrable (μ₀ j) volume)
    (hc : ∀ j ∈ Finset.univ.erase i, HasCompactSupport (μ₀ j))
    (hμ : ∀ j ∈ Finset.univ.erase i, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (b j t) s → μ j t y=0) :
    IsOpen (PhysicalMovingBallGradientC1.domain T r (b i)) ∧
      ContDiffOn ℝ 1 (gradient Γ ε μ i) (PhysicalMovingBallGradientC1.domain T r (b i)) ∧
      ∀ p ∈ PhysicalMovingBallGradientC1.domain T r (b i), ∀ v : Plane,
        (∀ j ∈ Finset.univ.erase i, Integrable (ExteriorMaterialRate.materialDensity
          (fun z => (Γ*ε j)*μ j p.1 z) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (gradient Γ ε μ i) p (1,v) = materialRate Γ ε μ Ω i p v := by
  let U := PhysicalMovingBallGradientC1.domain T r (b i)
  let J : Finset (Fin 4) := Finset.univ.erase i
  have hSingle (j : Fin 4) (hj : j ∈ J) :=
    PhysicalMovingBallGradientC1.gradient_c1_material hT hmargin hbi hbi1 (hb j hj)
      (fun t ht => hsep t ht j hj) hflow hΩtr hΩ1 hΩTop (htr j hj) (h1 j hj)
      (hc j hj) (hμ j hj) (fun t ht => hcarrier t ht j hj)
  have hJ : J.Nonempty := by
    apply Finset.card_pos.mp
    simp only [J,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    norm_num
  obtain ⟨j₀,hj₀⟩ := hJ
  have hOpen : IsOpen U := (hSingle j₀ hj₀).1
  let A (p : ℝ × Plane) := ∑ j ∈ J, (Γ*ε j) • PhysicalMovingBallGradientC1.gradient (μ j) p
  have hEq (p : ℝ × Plane) (hp : p ∈ U) : A p=gradient Γ ε μ i p := by
    have hd (j : Fin 4) (hj : j ∈ J) : HasFDerivAt (canonicalVelocity (μ j p.1))
        (fderiv ℝ (canonicalVelocity (μ j p.1)) p.2) p.2 := by
      have hac : ContinuousOn (b i) (Icc (0 : ℝ) T) := by
        simpa only [uIcc_of_le hT.le] using hbi.continuousOn
      obtain ⟨K,hK,hgap,hKg,hTube⟩ := SeparatedMovingBallTube.exists_compact_active_tube
        hmargin hac (hb j hj) (fun t ht => hsep t ht j hj) (fun t ht => hcarrier t ht j hj)
      have hx : p.2-b i p.1 ∈ Metric.closedBall (0 : Plane) r := by
        simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using Metric.ball_subset_closedBall hp.2
      have hactive : ∀ᵐ y ∂(volume : Measure Plane), μ j p.1 y ≠ 0 → ell-r-s ≤ ‖p.2-y‖ := by
        have hh := hTube p.1 ⟨hp.1.1.le,hp.1.2.le⟩ (p.2-b i p.1) hx
        filter_upwards [hh] with y hy hn
        have he : b i p.1+(p.2-b i p.1)=p.2 := by abel
        simpa only [he] using hKg _ (hy hn)
      have hm := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj)
        (memLp_one_iff_integrable.mpr (h1 j hj)) p.1 ⟨hp.1.1.le,hp.1.2.le⟩).1
      exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp hm) aemeasurable_id
        (by linarith only [hmargin] : 0 < ell-r-s) hactive).2.2.differentiableAt.hasFDerivAt
    have heField : CompanionPatchAllDerivatives.field Γ ε (fun j => μ j p.1) i =
        ∑ j ∈ J, (Γ*ε j) • canonicalVelocity (μ j p.1) := by
      funext x
      simp only [CompanionPatchAllDerivatives.field,J,Finset.sum_apply,Pi.smul_apply]
    have hD := HasFDerivAt.sum (fun j hj => (hd j hj).const_smul (Γ*ε j))
    simpa only [A,gradient,PhysicalMovingBallGradientC1.gradient,heField] using hD.fderiv.symm
  have hAC : ContDiffOn ℝ 1 A U := ContDiffOn.sum (fun j hj => (hSingle j hj).2.1.const_smul (Γ*ε j))
  refine ⟨hOpen,hAC.congr (fun p hp => (hEq p hp).symm),?_⟩
  intro p hp v
  have hRows (j : Fin 4) (hj : j ∈ J) : Integrable (ExteriorMaterialRate.materialDensity
      (fun z => (Γ*ε j)*μ j p.1 z) p.2 v (canonicalVelocity (Ω p.1))) volume := by
    have hi := ((hSingle j hj).2.2 p hp v).1
    have he : ExteriorMaterialRate.materialDensity (fun z => (Γ*ε j)*μ j p.1 z)
        p.2 v (canonicalVelocity (Ω p.1)) = fun y => (Γ*ε j) •
          ExteriorMaterialRate.materialDensity (μ j p.1) p.2 v (canonicalVelocity (Ω p.1)) y := by
      funext y
      simp only [ExteriorMaterialRate.materialDensity,mul_smul]
    rw [he]
    convert! hi.smul (Γ*ε j) using 1
  have hD := HasFDerivAt.fun_sum (fun j hj => (((hSingle j hj).2.1.contDiffAt
    (hOpen.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (Γ*ε j))
  have hDA : HasFDerivAt A (∑ j ∈ J, (Γ*ε j) •
      fderiv ℝ (PhysicalMovingBallGradientC1.gradient (μ j)) p) p := hD
  have hDF := hDA.congr_of_eventuallyEq (by
    filter_upwards [hOpen.mem_nhds hp] with p hp
    exact (hEq p hp).symm)
  refine ⟨hRows,?_⟩
  rw [hDF.fderiv]
  simp only [sum_apply,smul_apply,materialRate]
  apply Finset.sum_congr rfl
  intro j hj
  rw [((hSingle j hj).2.2 p hp v).2]
  simp only [ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]

end EulerLean.Patch.CompanionPhysicalGradientC1
