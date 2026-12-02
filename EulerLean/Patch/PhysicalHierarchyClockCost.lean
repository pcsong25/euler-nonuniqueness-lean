import EulerLean.Patch.PhysicalHierarchyMaterialNorm
import EulerLean.Patch.TransportedHierarchyClockCost

/-!
# Actual material-Jacobian envelopes and the original physical-clock cost

Source PDF pp.30--32, (4.3)--(4.4). The material envelope is the supremum
of the ACTUAL materialJacobian norm over ALL histories, interior physical
times, EXACTLY the whole-cluster/two-neutral-pair point sets and their
observed components. Its frozen direction retains the actual companion
patch fields. No material-norm or current canonical-partition identity
is an input.

Original transport/initial data give the actual derivative identity and
whole-ball norm congruence. The closed-time original-integral envelope
then bounds this actual interior derivative envelope. Its RAW finiteness
precedes real conversion. Actual gradient/Hessian envelopes and this
actual material envelope have the ORIGINAL physical four-term cost,
genuinely integrable with cutoff-independent O(h^beta) bound on every
physical interval of length at most one. The constants are envelopes;
no measurability of time-dependent spatial norms is asserted. Interior
material times preserve the established endpoint convention, with no
endpoint or higher-time tag jet.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchyClockCost
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def materialRaw {ι : Type*} (q L δ T : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ι → ℕ → Fin 4 → ℝ → Plane → ℝ) (Z : ι → ℝ → Plane)
    (b : ι → ℝ → Fin 4 → Plane) : ℝ≥0∞ :=
  ⨆ κ, ⨆ t ∈ Ioo (0 : ℝ) T, ⨆ P ∈ TransportedHierarchyClockCost.sourcePointSets, ⨆ i ∈ P,
    eLpNorm (PhysicalHierarchyMaterialNorm.material q L N n ε (μ κ) (b κ t) P i t) ⊤
      ((volume : Measure Plane).restrict
        (Metric.ball (Z κ t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)))

theorem bounds_and_cost {ι : Type*} {T q L δ c a b : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hsep : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1)
    (hab : a ≤ b) (hlen : b-a ≤ 1) {n N : ℕ} (hnN : n ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Ω : ι → ℝ → Plane → ℝ} {Ω₀ : ι → Plane → ℝ} {X Y : ι → ℝ → Plane → Plane}
    (hflow : ∀ κ, Flow.IsInvertibleRegularLagrangianFlowOn T
      (fun t => canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (hΩtr : ∀ κ, Flow.ExactTransportOn T (Ω κ) (Ω₀ κ) (X κ))
    (hΩ1 : ∀ κ, MemLp (Ω₀ κ) 1 volume) (hΩTop : ∀ κ, MemLp (Ω₀ κ) ⊤ volume)
    (μ : ι → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ι → ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ κ, ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ κ k j) (μ₀ κ k j) (X κ))
    (hInit : ∀ κ, Ω₀ κ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε (μ₀ κ))
    (h1 : ∀ κ, ∀ k ≤ N, ∀ j, MemLp (μ₀ κ k j) 1 volume)
    (hTop : ∀ κ, ∀ k ≤ N, ∀ j, MemLp (μ₀ κ k j) ⊤ volume)
    (hpos : ∀ κ, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ κ k j y)
    (hmass : ∀ κ, ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ κ k j y)=1)
    (hsupp : ∀ κ, ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ κ k j))
    (hμ : ∀ κ, ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ κ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ι → ℝ → Plane)
    (hZ : ∀ κ, AbsolutelyContinuousOnInterval (Z κ) 0 T)
    (hZ1 : ∀ κ, ContDiffOn ℝ 1 (Z κ) (Ioo 0 T)) (centers : ι → ℝ → Fin 4 → Plane)
    (hsupport : ∀ κ, ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j,
      SourceEssentialSupport.essentialSupport (μ κ k j t) ⊆
        Metric.ball (Z κ t+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hbi : ∀ κ, ∀ t ∈ Icc (0 : ℝ) T, ∀ P ∈ TransportedHierarchyClockCost.sourcePointSets,
      ∀ i ∈ P, centers κ t i ∈ Metric.closedBall
        (Z κ t+(Scales.R L n : Plane)) (2*δ*Scales.R L n))
    (hpoint : ∀ κ, ∀ t ∈ Icc (0 : ℝ) T, ∀ P ∈ TransportedHierarchyClockCost.sourcePointSets,
      ∀ i ∈ P, ∀ j ∈ P.erase i, c*Scales.d q L n ≤ ‖centers κ t i-centers κ t j‖)
    (hpatch : ∀ κ, ∀ t ∈ Icc (0 : ℝ) T, ∀ P ∈ TransportedHierarchyClockCost.sourcePointSets,
      ∀ i ∈ P, ∀ j ∈ Finset.univ\P, ∀ᵐ y ∂(volume : Measure Plane),
        μ κ n j t y ≠ 0 → c*Scales.d q L n ≤ ‖centers κ t i-y‖)
    (hsame : ∀ κ, ∀ t ∈ Icc (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ κ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ κ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    let A := TransportedHierarchyClockCost.gradientRaw q L δ T N n ε μ Z
    let B := materialRaw q L δ T N n ε μ Z centers
    let H := TransportedHierarchyClockCost.hessianRaw q L δ T N n ε μ Z
    B ≤ TransportedHierarchyClockCost.materialRaw q L δ T N n ε μ Z centers ∧
      B ≤ ENNReal.ofReal ((131072/c)*Scales.h L^(2*Scales.beta q-1)) ∧ B < ⊤ ∧
      B.toReal ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) ∧
      IntervalIntegrable (fun _ : ℝ => Scales.ExteriorClockCosts.physicalCost q L n
        A.toReal B.toReal H.toReal) volume a b ∧
      (∫ _t in a..b, Scales.ExteriorClockCosts.physicalCost q L n A.toReal B.toReal H.toReal) ≤
        (65856+131072/c)*Scales.h L^Scales.beta q := by
  let A := TransportedHierarchyClockCost.gradientRaw q L δ T N n ε μ Z
  let B := materialRaw q L δ T N n ε μ Z centers
  let H := TransportedHierarchyClockCost.hessianRaw q L δ T N n ε μ Z
  have hKernel := TransportedHierarchyClockCost.bounds_and_cost hq hL hsep hδ hδmax hc hc1
    hab hlen hnN hflow μ μ₀ htr h1 hTop hpos hmass ε hε Z centers hsupport hbi hpoint hpatch hsame
  have hcarrier (κ : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : ℕ) (hk : k ≤ N) (j : Fin 4) :
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall
        (Z κ t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ κ k j t y=0 := by
    have hp := ActiveTransportTransfer.properties_of_original_transport ((hflow κ).inverse_at t ht)
      (htr κ k hk j t ht) (memLp_one_iff_integrable.mp (h1 κ k hk j)) (hpos κ k hk j)
    have hz := SourceEssentialSupport.ae_zero_outside hp.1.aestronglyMeasurable hp.2.1
    filter_upwards [hz] with y hy hout
    exact hy (fun hin => hout (Metric.ball_subset_closedBall (hsupport κ t ht k hk j hin)))
  have hCompare : B ≤ TransportedHierarchyClockCost.materialRaw q L δ T N n ε μ Z centers := by
    refine iSup_le (fun κ => iSup_le (fun t => iSup_le (fun ht => iSup_le (fun P =>
      iSup_le (fun hP => iSup_le (fun i => iSup_le (fun hi => ?_)))))))
    have htC : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
    have hNorm := PhysicalHierarchyMaterialNorm.essential_norm_bound hT hq hL hsep hδ hδmax hc hc1 hnN ε hε
      (hZ κ) (hZ1 κ) (hflow κ) (hΩtr κ) (hΩ1 κ) (hΩTop κ) (μ κ) (μ₀ κ)
      (htr κ) (hInit κ) (h1 κ) (hTop κ) (hpos κ) (hmass κ) (hsupp κ) (hμ κ) (hcarrier κ)
      t ht (centers κ t) P i (hbi κ t htC P hP i hi) (hpoint κ t htC P hP i hi)
      (hpatch κ t htC P hP i hi) (hsame κ t htC)
    have he := eLpNorm_congr_ae (p := ⊤)
      (μ := (volume : Measure Plane).restrict
        (Metric.ball (Z κ t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)))
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      (fun x hx => hNorm.1 x hx))
    rw [he]
    exact le_iSup_of_le κ (le_iSup_of_le t (le_iSup_of_le htC (le_iSup_of_le P
      (le_iSup_of_le hP (le_iSup_of_le i (le_iSup_of_le hi le_rfl))))))
  have hRaw := hCompare.trans hKernel.2.1.1
  have hFinite := hRaw.trans_lt ENNReal.ofReal_lt_top
  have hC : 0 ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) :=
    mul_nonneg (div_nonneg (by norm_num) hc.le) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal hC)
  have hCost := Scales.ExteriorClockCosts.constant_integrated_cost_bound
    (CA := 64) (CB := 131072/c) (CH := 256) hq (Scales.L_pos_of_log_eight_le hL).le n hab hlen
    (by norm_num) (div_nonneg (by norm_num) hc.le) (by norm_num)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hKernel.1.2.2 hReal hKernel.2.2.1.2.2
  refine ⟨hCompare,hRaw,hFinite,hReal,hCost.1,?_⟩
  convert! hCost.2 using 1
  ring

end EulerLean.Patch.PhysicalHierarchyClockCost
