import EulerLean.Patch.PhysicalUpperGradientPath
import EulerLean.Patch.PhysicalNeutralGradientTails
import EulerLean.Foundation.FullAgeQuadraticWeightedCost

/-! Printed p. 58. Integrate the true physical quiet or strictly deeper
gradient with the effective rate along a closed receiver prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WeightedPhysicalGradientTails
open Set MeasureTheory Euler Vortex ConfigurationField Scales
open PhysicalNeutralGradientTails
open CurrentWeightedDifferenceIntegral CorrectedEnergyStatic HierarchyQuietSelectedNeutralUpperC1
open scoped ENNReal Topology

/-- Absolute integrability and the price of the actual weighted function,
including a prefix ending at zero. -/
def Weighted (a g : ℝ → ℝ) (S cost : ℝ) : Prop :=
  ContinuousOn g (Icc (0:ℝ) S) ∧ IntegrableOn g (Icc 0 S) ∧
  IntegrableOn (fun s => weight a s*g s) (Icc 0 S) ∧
  (∫ s in 0..S, weight a s*g s) ≤ cost

private theorem polynomial {rate : ℝ} (hRate : 0 < rate) :
    ∃ W > 0, ∀ {S s₀ c : ℝ}, 0 ≤ S → 0 ≤ s₀ → 0 ≤ c → ∀ a g : ℝ → ℝ,
      IntegrableOn a (Icc 0 S) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), rate/2 ≤ a s) →
      ContinuousOn g (Icc 0 S) → (∀ s ∈ Icc (0:ℝ) S, g s ≤ c*(1+s₀+s)^2) →
      Weighted a g S (W*c*(1+s₀)^2) := by
  obtain ⟨C,hC,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds hRate
  refine ⟨4*C,by positivity,?_⟩
  intro S s₀ c hS hs₀ hc a g ha hL hg hb
  obtain ⟨hw,_,hI,hBd⟩ := hWeight (S:=S) (s0:=1+s₀) (r:=0) hS (by linarith) le_rfl (by norm_num) a ha hL
  simp only [zero_mul,zero_add] at hI hBd
  have hGI : IntegrableOn (fun s => weight a s*g s) (Icc 0 S) :=
    (hw.mul hg).integrableOn_compact isCompact_Icc
  have hMajor (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
      weight a s*g s ≤ c*(weight a s*(1+s₀+s)^2) :=
    (mul_le_mul_of_nonneg_left (hb s hs) (show 0 ≤ weight a s from (Real.exp_pos _).le)).trans_eq (mul_left_comm _ _ _)
  have hCompare := intervalIntegral.integral_mono_on hS
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hGI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hI).const_mul c) hMajor
  refine ⟨hg,hg.integrableOn_compact isCompact_Icc,hGI,?_⟩
  calc
    _ ≤ ∫ s in 0..S, c*(weight a s*(1+s₀+s)^2) := hCompare
    _ = c*(∫ s in 0..S, weight a s*(1+s₀+s)^2) := intervalIntegral.integral_const_mul _ _
    _ ≤ c*(C*(1+(1+s₀))^2) := mul_le_mul_of_nonneg_left hBd hc
    _ ≤ _ := by
      have hSqu : (1+(1+s₀))^2 ≤ 4*(1+s₀)^2 := by nlinarith only [hs₀,sq_nonneg s₀]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqu hC.le) hc).trans_eq (by ring)

private theorem age_bounds {r s : ℝ} (hr : r ≤ 1) (hs : 0 ≤ s) :
    r*s+s^2 ≤ (1+s)^2 ∧ r+s ≤ (1+s)^2 ∧ 1 ≤ (1+s)^2 := by
  have h := mul_le_mul_of_nonneg_right hr hs
  constructor
  · nlinarith only [h,hs]
  constructor <;> nlinarith only [hr,hs,sq_nonneg s]

/-- One weight constant works for both finite tails. The original
transport supplies continuity of each spatial derivative along the
given observer. The pointwise hypotheses are exactly the quiet/deep
estimates produced on the corresponding history. -/
theorem bounds {rate : ℝ} (hRate : 0 < rate) :
    ∃ W > 0, ∀ {T S tin q L δ : ℝ} {N n : ℕ}, 3 ≤ q → Real.log 8 ≤ L →
    0 ≤ δ → δ ≤ 1/64 → 0 ≤ S → 0 ≤ tin → tin+tau q L n*S ≤ T →
    ∀ {w F Y : ℝ → Plane → Plane}, Flow.IsInvertibleRegularLagrangianFlowOn T w F Y →
    ∀ (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ),
    (∀ j ≤ N, ∀ i, Flow.ExactTransportOn T (μ j i) (μ₀ j i) F) →
    (∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume) →
    ∀ (Z X : ℝ → Plane), ContinuousOn Z (Icc (0:ℝ) S) → ContinuousOn X (Icc (0:ℝ) S) →
    let τ := tau q L n
    let t := fun s : ℝ => tin+τ*s
    let s₀ := tin/τ
    let r := tau q L (n+1)/τ
    let p := positionRatio q L n
    let U := fun k s => HierarchyNormalizedRemoteSplit.upper q L N k strength μ (t s)
    let g := fun k s => τ*‖fderiv ℝ (U k s) (X s)‖/epsilon q L n
    (∀ s ∈ Icc (0:ℝ) S, X s ∈ Metric.closedBall (Z s+(R L n:Plane)) (2*δ*R L n)) →
    (∀ s ∈ Icc (0:ℝ) S, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z s+(R L j:Plane)) (δ*R L j) → μ j i (t s) y = 0) →
    ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 S) →
    (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), rate/2 ≤ a s) →
    ((∀ s ∈ Icc (0:ℝ) S, QuietEstimate q L (t s) N n μ ∧ X s ∈ Metric.closedBall
      (SourceRigidResidual.mean (fun i => center (μ n i (t s)))) (2*d q L n)) →
      Weighted a (g n) S (W*(32*impulseConstant*p^2+192*costConstant*r)*(1+s₀)^2)) ∧
    ∀ CI CB : ℝ, 0 ≤ CI → 0 ≤ CB →
      (∀ s ∈ Icc (0:ℝ) S, DeepEstimate q L CI CB (t s) N n μ (X s)) →
      let G := radialRatio L (n+1)^(2*nu q)
      let H := radialRatio L n^(nu q-3)*G
      Weighted a (g (n+1)) S (W*(32*CI*p^2*H+192*CB*G)*(1+s₀)^2) := by
  obtain ⟨W,hW,hPoly⟩ := polynomial hRate
  refine ⟨W,hW,?_⟩
  intro T S tin q L δ N n hq hL hδ hδmax hS htin hEnd w F Y hFlow μ μ₀ htr h1 Z X hZ hX
  dsimp only
  intro hObs hCar a ha hLow
  let τ := tau q L n
  let t := fun s : ℝ => tin+τ*s
  let s₀ := tin/τ
  let r (j : ℕ) := tau q L j/τ
  let p := positionRatio q L n
  let G := radialRatio L (n+1)^(2*nu q)
  let H := radialRatio L n^(nu q-3)*G
  let U (k : ℕ) (s : ℝ) := HierarchyNormalizedRemoteSplit.upper q L N k strength μ (t s)
  let g (k : ℕ) (s : ℝ) := τ*‖fderiv ℝ (U k s) (X s)‖/epsilon q L n
  have hτ : 0 < τ := tau_pos q L n
  have hs₀ : 0 ≤ s₀ := div_nonneg htin hτ.le
  have hTime : MapsTo t (Icc 0 S) (Icc 0 T) := fun s hs =>
    ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have ht : Continuous t := by dsimp only [t]; fun_prop
  have hClock (s : ℝ) : t s/τ = s₀+s := by dsimp only [t,s₀]; field_simp [hτ.ne']
  have hr {j : ℕ} (hj : n ≤ j) : r j ≤ 1 := (div_le_one hτ).mpr
    (HierarchyNeutralTailClock.tau_le hq (L_pos_of_log_eight_le hL).le hj)
  have hG : 0 ≤ G := Real.rpow_nonneg (radialRatio_pos L (n+1)).le _
  have hH : 0 ≤ H := mul_nonneg (Real.rpow_nonneg (radialRatio_pos L n).le _) hG
  have hg {k : ℕ} (hk : n ≤ k) : ContinuousOn (g k) (Icc (0:ℝ) S) :=
    ((PhysicalUpperGradientPath.continuous_upper hk hL hδ hδmax hFlow strength μ μ₀ htr h1
      t ht.continuousOn hTime Z X hZ hX hObs hCar).2.norm.const_mul τ).div_const _
  constructor
  · intro hQ
    have hCI : 0 ≤ impulseConstant := by dsimp [impulseConstant]; positivity
    have hCB : 0 ≤ costConstant := by norm_num [costConstant]
    have hRatio : 0 ≤ r (n+1) := div_nonneg (tau_pos q L _).le hτ.le
    apply hPoly hS hs₀ (show 0 ≤ 32*impulseConstant*p^2+192*costConstant*r (n+1) by positivity)
      a (g n) ha hLow (hg le_rfl)
    intro s hs
    obtain ⟨hQat,hXat⟩ := hQ s hs
    have hD := (hQat (X s) hXat).2.2.2.1
    change g n s ≤ 32*(impulseConstant*p^2*(r (n+1)*(t s/τ)+(t s/τ)^2))+192*(costConstant*r (n+1)) at hD
    rw [hClock] at hD
    have hB := age_bounds (hr (Nat.le_succ n)) (add_nonneg hs₀ hs.1)
    calc
      _ ≤ _ := hD
      _ ≤ (32*impulseConstant*p^2)*((1+(s₀+s))^2)+(192*costConstant*r (n+1))*((1+(s₀+s))^2) := by
        rw [←mul_assoc,←mul_assoc (32:ℝ) impulseConstant,←mul_assoc (192:ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_left hB.1 (by positivity))
          (le_mul_of_one_le_right (by positivity) hB.2.2)
      _ = _ := by ring
  · intro CI CB hCI hCB hD
    apply hPoly hS hs₀ (show 0 ≤ 32*CI*p^2*H+192*CB*G by positivity)
      a (g (n+1)) ha hLow (hg (Nat.le_succ n))
    intro s hs
    have hDat := (hD s hs).2.2.1
    change g (n+1) s ≤ 32*(CI*p^2*H*(r (n+2)*(t s/τ)+(t s/τ)^2))+192*(CB*G*(r (n+2)+t s/τ)) at hDat
    rw [hClock] at hDat
    have hB := age_bounds (hr (by omega : n ≤ n+2)) (add_nonneg hs₀ hs.1)
    calc
      _ ≤ _ := hDat
      _ ≤ (32*CI*p^2*H)*((1+(s₀+s))^2)+(192*CB*G)*((1+(s₀+s))^2) := by
        simp only [mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB.1 hH) (sq_nonneg p)) hCI) (by norm_num))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB.2.1 hG) hCB) (by norm_num))
      _ = _ := by ring

end EulerLean.Patch.WeightedPhysicalGradientTails
