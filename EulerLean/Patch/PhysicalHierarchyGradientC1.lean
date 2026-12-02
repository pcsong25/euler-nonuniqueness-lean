import EulerLean.Patch.PhysicalCanonicalGradientC1
import EulerLean.Patch.HierarchyExteriorOperatorTransport

/-!
# Actual finite physical exterior gradient C1 and material identity

Source PDF pp.30--32. All four signed canonical tag fields at every OTHER
index are retained through the inclusive physical cutoff. Genuine source
clearance and current L1 first identify the actual finite spatial gradient.
Primary finite-sum calculus transfers the proved physical tag C1 laws to
that ORIGINAL gradient on the actual open physical tube. Every physical
signed material row is integrable before the finite material identity.
The resulting actual Jacobian formula holds at EVERY interior point and
for ANY observed direction v. No current velocity partition, derivative
oracle, quantitative budget, same datum for different histories or higher
time regularity is assumed or asserted.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchyGradientC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def gradient (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j p.1)) p.2

def materialRate (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ) (p : ℝ × Plane) (v : Plane) : Plane →L[ℝ] Plane :=
  ∑ k ∈ (Finset.range (N+1)).erase n, ∑ j : Fin 4,
    ∫ y : Plane, ExteriorMaterialRate.materialDensity
      (fun z => (Scales.Gamma q L k*ε j)*μ k j p.1 z) p.2 v (canonicalVelocity (Ω p.1)) y

theorem gradient_c1_material {T L δ : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (q : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    {Z : ℝ → Plane} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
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
    IsOpen (PhysicalCanonicalGradientC1.domain T L δ n Z) ∧
      ContDiffOn ℝ 1 (gradient q L N n ε μ) (PhysicalCanonicalGradientC1.domain T L δ n Z) ∧
      ∀ p ∈ PhysicalCanonicalGradientC1.domain T L δ n Z, ∀ v : Plane,
        (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j,
          Integrable (ExteriorMaterialRate.materialDensity
            (fun z => (Scales.Gamma q L k*ε j)*μ k j p.1 z) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (gradient q L N n ε μ) p (1,v) = materialRate q L N n ε μ Ω p v := by
  let U := PhysicalCanonicalGradientC1.domain T L δ n Z
  let s : Finset ℕ := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ s) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hnk (k : ℕ) (hk : k ∈ s) : n ≠ k := (Finset.mem_erase.mp hk).1.symm
  have hSingle (k : ℕ) (hk : k ∈ s) (j : Fin 4) :=
    PhysicalCanonicalGradientC1.gradient_c1_material hT hL hδ hδmax (hnk k hk) hZ hZ1
      hflow hΩtr hΩ1 hΩTop (htr k (hkN k hk) j) (h1 k (hkN k hk) j)
      (hc k (hkN k hk) j) (hμ k (hkN k hk) j) (fun t ht => hcarrier t ht k (hkN k hk) j)
  have hOpen : IsOpen U := by
    let B : Set (ℝ × Plane) := Ioo (0 : ℝ) T ×ˢ univ
    let V : Set (ℝ × Plane) := Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) (2*δ*Scales.R L n)
    let F := PhysicalCanonicalGradientC1.inverseFrame L n Z
    have hF : ContDiffOn ℝ 1 F B := contDiffOn_fst.prodMk ((contDiffOn_snd.sub
      (hZ1.comp contDiffOn_fst (fun _ hp => hp.1))).sub contDiffOn_const)
    have hh : IsOpen (B ∩ F ⁻¹' V) := hF.continuousOn.isOpen_inter_preimage
      (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioo.prod Metric.isOpen_ball)
    have he : B ∩ F ⁻¹' V=U := by
      ext p
      simp only [B,V,F,U,PhysicalCanonicalGradientC1.domain,PhysicalCanonicalGradientC1.inverseFrame,
        mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true,Metric.mem_ball,dist_eq_norm,
        sub_zero,sub_add_eq_sub_sub,mem_ofPred_eq]
      tauto
    rwa [he] at hh
  let G (k : ℕ) (j : Fin 4) (p : ℝ × Plane) :=
    (Scales.Gamma q L k*ε j) • PhysicalCanonicalGradientC1.gradient (μ k j) p
  let A (p : ℝ × Plane) := ∑ k ∈ s, ∑ j : Fin 4, G k j p
  have hEq (p : ℝ × Plane) (hp : p ∈ U) : A p=gradient q L N n ε μ p := by
    have hd (k : ℕ) (hk : k ∈ s) (j : Fin 4) :
        HasFDerivAt (canonicalVelocity (μ k j p.1))
          (fderiv ℝ (canonicalVelocity (μ k j p.1)) p.2) p.2 := by
      have hm := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
        (htr k (hkN k hk) j) (memLp_one_iff_integrable.mpr (h1 k (hkN k hk) j))
        p.1 ⟨hp.1.1.le,hp.1.2.le⟩).1
      have hgap := StoppedHierarchySeparation.active_source_gap hL hδ hδmax (hnk k hk) (Z p.1) p.2
        (Metric.ball_subset_closedBall hp.2) (hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩ k (hkN k hk) j)
      have he : 0 < max (Scales.R L n) (Scales.R L k) :=
        (Scales.R_pos L n).trans_le (le_max_left _ _)
      exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp hm)
        aemeasurable_id (half_pos he) hgap).2.2.differentiableAt.hasFDerivAt
    have heField : HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j p.1) =
        ∑ k ∈ s, ∑ j : Fin 4, (Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j p.1) := by
      funext x
      simp only [HierarchyExteriorFiniteGradient.field,s,Finset.sum_apply,Pi.smul_apply]
    have hD := HasFDerivAt.sum (fun k hk => HasFDerivAt.sum
      (fun j (_ : j ∈ Finset.univ) => (hd k hk j).const_smul (Scales.Gamma q L k*ε j)))
    simpa only [A,G,gradient,PhysicalCanonicalGradientC1.gradient,heField] using hD.fderiv.symm
  have hAC : ContDiffOn ℝ 1 A U := ContDiffOn.sum (fun k hk => ContDiffOn.sum
    (fun j (_ : j ∈ Finset.univ) => (hSingle k hk j).2.1.const_smul (Scales.Gamma q L k*ε j)))
  refine ⟨hOpen,hAC.congr (fun p hp => (hEq p hp).symm),?_⟩
  intro p hp v
  have hRows (k : ℕ) (hk : k ∈ s) (j : Fin 4) :
      Integrable (ExteriorMaterialRate.materialDensity
        (fun z => (Scales.Gamma q L k*ε j)*μ k j p.1 z) p.2 v (canonicalVelocity (Ω p.1))) volume := by
    have hi := ((hSingle k hk j).2.2 p hp v).1
    have he : ExteriorMaterialRate.materialDensity
        (fun z => (Scales.Gamma q L k*ε j)*μ k j p.1 z) p.2 v (canonicalVelocity (Ω p.1)) =
        fun y => (Scales.Gamma q L k*ε j) •
          ExteriorMaterialRate.materialDensity (μ k j p.1) p.2 v (canonicalVelocity (Ω p.1)) y := by
      funext y
      simp only [ExteriorMaterialRate.materialDensity,mul_smul]
    rw [he]
    convert! hi.smul (Scales.Gamma q L k*ε j) using 1
  have hD := HasFDerivAt.fun_sum (fun k hk => HasFDerivAt.fun_sum
    (fun j (_ : j ∈ Finset.univ) => (((hSingle k hk j).2.1.contDiffAt (hOpen.mem_nhds hp)).differentiableAt
      (by norm_num)).hasFDerivAt.const_smul (Scales.Gamma q L k*ε j)))
  have hDA : HasFDerivAt A
      (∑ k ∈ s, ∑ j : Fin 4, (Scales.Gamma q L k*ε j) •
        fderiv ℝ (PhysicalCanonicalGradientC1.gradient (μ k j)) p) p := hD
  have hDF := hDA.congr_of_eventuallyEq (by
    filter_upwards [hOpen.mem_nhds hp] with r hr
    exact (hEq r hr).symm)
  refine ⟨hRows,?_⟩
  rw [hDF.fderiv]
  simp only [sum_apply,smul_apply,materialRate]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j _
  rw [((hSingle k hk j).2.2 p hp v).2]
  simp only [ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]

end EulerLean.Patch.PhysicalHierarchyGradientC1
