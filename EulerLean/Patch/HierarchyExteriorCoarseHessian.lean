import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Scales.ExteriorHierarchyCoarseSums

/-!
# Actual coarse exterior Hessians at every observed index

Source: PDF pages 30--32, the Hessian part of (4.1). The exact cubic
finite mass sum is bounded at the SAME observed radius R_n, including
n=0. The original canonical field's genuine second-derivative coefficient
rows and neighborhood derivative identity precede its operator bound.
Actual spatial smoothness then gives measurable raw Hessians; their top
norm is finite BEFORE its real conversion. All four signed components and
every other finite index remain in the original field.

No current derivative, exterior estimate, time derivative, joint spacetime
smoothness, completed bootstrap or Euler-family existence is assumed.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyExteriorCoarseHessian
open Set MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped ENNReal Topology

theorem other_index_hessian_mass_sum_le {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    {n N:ℕ} (hnN:n≤N):
    (∑k∈(Finset.range (N+1)).erase n,
      Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^3)≤
      4*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
  rw [HierarchyExteriorHessian.other_index_mass_sum_eq
    (Scales.L_pos_of_log_eight_le hL).le hnN]
  exact Scales.ExteriorHierarchyCoarseSums.hessian_mass_sum_le hq hL n (N-n)

theorem finite_field_hessian_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hx:x∈Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)):
    (∀k∈(Finset.range (N+1)).erase n,∀j,
      Integrable (fun y:Plane=>μ k j y • antiLinear (2*Complex.I/(star (x-y))^3)) volume) ∧
    HasFDerivAt (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ))
      (∑k∈(Finset.range (N+1)).erase n,∑j:Fin 4,(Scales.Gamma q L k*ε j) •
        (antiLinearMap.comp (∫y:Plane,μ k j y • antiLinear (2*Complex.I/(star (x-y))^3)))) x ∧
    ‖fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ)) x‖≤
      256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  have hkN (k:ℕ) (hk:k∈s):k≤N:=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hsource (k:ℕ) (hk:k∈s) (j:Fin 4):=
    HierarchyExteriorHessian.source_hessian_bound hL hδ hδmax
      (Finset.mem_erase.mp hk).1.symm Z x (hμ k (hkN k hk) j)
      (hpos k (hkN k hk) j) (hmass k (hkN k hk) j)
      (Metric.ball_subset_closedBall hx) (hcarrier k (hkN k hk) j)
  obtain ⟨hRows,hDF⟩:=HierarchyExteriorHessian.finite_field_second_derivative
    hL hδ hδmax ε μ Z x hμ hpos hmass hcarrier hx
  refine ⟨hRows,hDF,?_⟩
  rw [hDF.fderiv]
  let T:ℕ→Fin 4→Plane→L[ℝ](Plane→L[ℝ]Plane):=fun k j=>
    antiLinearMap.comp (∫y:Plane,μ k j y • antiLinear (2*Complex.I/(star (x-y))^3))
  have hT:∀k∈s,∀j,‖T k j‖≤16/(max (Scales.R L n) (Scales.R L k))^3:=by
    intro k hk j
    dsimp only [T]
    rw [←(hsource k hk j).2.1.fderiv]
    exact (hsource k hk j).2.2
  have hsum:=HierarchyExteriorHessian.norm_signed_four_operator_sum_le s (Scales.Gamma q L) ε T
    (fun k=>16/(max (Scales.R L n) (Scales.R L k))^3)
    (fun k _=>(Scales.Gamma_pos q L k).le) hε hT
  apply hsum.trans
  calc
    _=64*∑k∈s,Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^3:=by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _≤64*(4*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)):=
      mul_le_mul_of_nonneg_left (other_index_hessian_mass_sum_le hq hL hnN) (by norm_num)
    _=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by ring

theorem hessian_essential_norm_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ) (Z:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0):
    let S:=Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
    let D:=fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ))
    let C:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    MemLp D ⊤ ((volume:Measure Plane).restrict S) ∧
      eLpNorm D ⊤ ((volume:Measure Plane).restrict S)≤ENNReal.ofReal C ∧
      eLpNorm D ⊤ ((volume:Measure Plane).restrict S)<⊤ ∧
      (eLpNorm D ⊤ ((volume:Measure Plane).restrict S)).toReal≤C:=by
  dsimp only
  have hC:=(HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) (n:=n)
    hL hδ hδmax ε μ Z hμ hcarrier).1
  have hD:=(contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hC
  have hD2:=(contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hD.2
  have hASM:=hD2.2.continuousOn.aestronglyMeasurable (μ:=(volume:Measure Plane))
    Metric.isOpen_ball.measurableSet
  have hbound:∀ᵐx ∂((volume:Measure Plane).restrict
      (Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))),
      ‖fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ)) x‖≤
        256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (finite_field_hessian_bound hq hL hδ hδmax hnN ε hε μ Z x hμ hpos hmass hcarrier hx).2.2
  have hraw:=eLpNormEssSup_le_of_ae_bound
    (f:=fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ))) hbound
  rw [←eLpNorm_exponent_top] at hraw
  have hfinite:=hraw.trans_lt ENNReal.ofReal_lt_top
  have hc:0≤256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  exact ⟨memLp_top_of_bound hASM _ hbound,hraw,hfinite,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw).trans_eq (ENNReal.toReal_ofReal hc)⟩

end EulerLean.Patch.HierarchyExteriorCoarseHessian
