import EulerLean.Patch.NonselfCentroidBallSpatial
import EulerLean.Patch.CanonicalHierarchyComponent
import EulerLean.Patch.CentroidAveragingError

/-!
# Actual self-free hierarchy centroid averages and quadratic point error

Source PDF pp.32,75, (4.5)/(7.1). Actual singular-product integrability
precedes the exact ZERO self average. The original finite canonical
density average equals the average of its LITERAL nonself field. The
actual spatial all-order hierarchy bound derives its genuine Hessian on
the whole receiving centroid ball; the existing true vector Taylor
theorem then bounds the mean-minus-point difference by that Hessian
constant times the ORIGINAL variance. No assigned self cancellation,
Taylor error, Hessian/jet/norm oracle or centroid ODE is supplied.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyCentroidAverage
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem self_free_mean (q L : ℝ) {k N : ℕ} (hkN : k ≤ N) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → Plane → ℝ) (i : Fin 4)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ j l) ⊤ volume) :
    Integrable (fun x : Plane => μ k i x • canonicalVelocity (μ k i) x) volume ∧
      (∫ x : Plane, μ k i x • canonicalVelocity (μ k i) x)=0 ∧
      Integrable (fun x : Plane => μ k i x •
        canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) x) volume ∧
      Integrable (fun x : Plane => μ k i x • HierarchyVelocitySplitting.nonself q L N k i ε μ x) volume ∧
      (∫ x : Plane, μ k i x • canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) x)=
        ∫ x : Plane, μ k i x • HierarchyVelocitySplitting.nonself q L N k i ε μ x := by
  have hSelf := KernelMoment.canonical_self_centroid_cancellation (h1 k hkN i) (hTop k hkN i)
  have hDensity : MemLp (HierarchyVelocitySplitting.density q L N ε μ) 1 volume :=
    memLp_finsetSum (Finset.range (N+1)) (fun j hj => memLp_finsetSum Finset.univ
      (fun l _ => (h1 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l).const_mul
        (Scales.Gamma q L j*ε l)))
  have hFull := (CentroidAveragingError.pairAverage_fubini (h1 k hkN i) (hTop k hkN i) hDensity).2.1
  have hScaled : Integrable (fun x : Plane => μ k i x •
      ((Scales.Gamma q L k*ε i) • canonicalVelocity (μ k i) x)) volume := by
    convert! hSelf.1.smul (Scales.Gamma q L k*ε i) using 1
    funext x
    exact smul_comm _ _ _
  have hSplit (x : Plane) : canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) x=
      (Scales.Gamma q L k*ε i) • canonicalVelocity (μ k i) x+
        HierarchyVelocitySplitting.nonself q L N k i ε μ x :=
    (HierarchyVelocitySplitting.canonical_total q L N ε μ h1 hTop x).2.trans
      (HierarchyVelocitySplitting.component_split q L hkN i ε μ x)
  have hNonself : Integrable (fun x : Plane => μ k i x •
      HierarchyVelocitySplitting.nonself q L N k i ε μ x) volume := by
    apply (hFull.sub hScaled).congr
    filter_upwards [] with x
    change μ k i x • canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) x-
      μ k i x • ((Scales.Gamma q L k*ε i) • canonicalVelocity (μ k i) x)=_
    rw [hSplit,smul_add,add_sub_cancel_left]
  refine ⟨hSelf.1,hSelf.2,hFull,hNonself,?_⟩
  have he : (fun x : Plane => μ k i x • canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) x)=
      fun x => μ k i x • ((Scales.Gamma q L k*ε i) • canonicalVelocity (μ k i) x)+
        μ k i x • HierarchyVelocitySplitting.nonself q L N k i ε μ x := by
    funext x
    rw [hSplit,smul_add]
  rw [he,integral_add hScaled hNonself]
  have hs : (∫ x : Plane, μ k i x • ((Scales.Gamma q L k*ε i) • canonicalVelocity (μ k i) x))=0 := by
    simp_rw [smul_comm (μ k i _) (Scales.Gamma q L k*ε i)]
    rw [integral_smul,hSelf.2,smul_zero]
  rw [hs,zero_add]

def hessianConstant (cstar : ℝ) : ℝ :=
  (512/cstar^2)*(16/cstar)^2*(Nat.factorial 2 : ℝ)

theorem point_error {q L δ cstar : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hc : 0 < cstar) (hc1 : cstar ≤ 1) (hMargin : Scales.h L*cstar/4 ≤ δ)
    {k N : ℕ} (hkN : k ≤ N) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    (μ : ℕ → Fin 4 → Plane → ℝ) (i : Fin 4) (Z : Plane)
    (h1 : ∀ j ≤ N, ∀ l, Integrable (μ j l) volume)
    (hTop : MemLp (μ k i) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ j l y)=1)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l y=0)
    (hbi : (∫ y : Plane, μ k i y • y) ∈
      Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ∈ Finset.univ.erase i, cstar*Scales.d q L k ≤
      ‖(∫ y : Plane, μ k i y • y)-(∫ y : Plane, μ k j y • y)‖)
    (hLocal : ∀ j : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (∫ z : Plane, μ k j z • z) (cstar*Scales.d q L k/32) → μ k j y=0) :
    Integrable (fun x : Plane => μ k i x • HierarchyVelocitySplitting.nonself q L N k i ε μ x) volume ∧
      Integrable (fun x : Plane => μ k i x * ‖x-(∫ y : Plane, μ k i y • y)‖^2) volume ∧
      ‖(∫ x : Plane, μ k i x • HierarchyVelocitySplitting.nonself q L N k i ε μ x)-
          HierarchyVelocitySplitting.nonself q L N k i ε μ (∫ y : Plane, μ k i y • y)‖ ≤
        (hessianConstant cstar/(Scales.tau q L k*Scales.d q L k))*
          ∫ x : Plane, μ k i x * ‖x-(∫ y : Plane, μ k i y • y)‖^2 := by
  let b : Fin 4 → Plane := fun j => ∫ y : Plane, μ k j y • y
  let r := cstar*Scales.d q L k/16
  have hcd : 0 < cstar*Scales.d q L k := mul_pos hc (Scales.d_pos q L k)
  have hr : 0 < r := div_pos hcd (by norm_num)
  have hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (b i) r → μ k i x=0 := by
    filter_upwards [hLocal i] with x hx hout
    apply hx
    exact fun hin => hout (Metric.closedBall_subset_ball (by dsimp only [r]; linarith only [hcd]) hin)
  have hBounds := NonselfCentroidBallSpatial.bounds_on_ball hq hL hScale hδ hδmax hc hc1 hMargin hkN
    ε hε μ b i Z h1 hpos hmass hcarrier hbi hsep (fun j _ => hLocal j) (le_refl (cstar*Scales.d q L k/4))
  have hB (x : Plane) (hx : ‖x-b i‖ < 2*r) :
      ContDiffAt ℝ 2 (HierarchyVelocitySplitting.nonself q L N k i ε μ) x ∧
        ‖fderiv ℝ (fderiv ℝ (HierarchyVelocitySplitting.nonself q L N k i ε μ)) x‖ ≤
          hessianConstant cstar/(Scales.tau q L k*Scales.d q L k) := by
    have hmem : x ∈ Metric.closedBall (b i) (cstar*Scales.d q L k/4) := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      dsimp only [r] at hx
      linarith only [hx,hcd]
    have hh := hBounds x hmem
    refine ⟨hh.2.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)),?_⟩
    have hn := hh.2.2 2 (by norm_num)
    rw [←norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at hn
    simpa only [hessianConstant,Nat.reduceSub,pow_one] using hn
  exact CentroidAveragingError.average_centroid_bound hr hTop (hpos k hkN i) (hmass k hkN i) hs
    (fun x hx => (hB x hx).1) (fun x hx => (hB x hx).2)

end EulerLean.Patch.HierarchyCentroidAverage
