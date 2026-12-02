import EulerLean.Patch.HierarchyExteriorHessian
import EulerLean.Euler.OffSourceKernelDivCurl
import EulerLean.Patch.ExteriorComplexAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Actual spatial smoothness and genuine exterior essential norms

Source: PDF pages 30--31, the spatial part of Lemma 4.2. Actual source gaps
and genuinely integrable kernel/operator rows first give the finite field's
real derivative and pointwise divergence/curl zero. The existing conjugate
Cauchy--Riemann theorem then proves actual holomorphy and C-infinity in
SPACE on the original doubled observation ball; no regularity is assigned.

The actual spatial derivatives are therefore continuous and AE strongly
measurable on that ball. The proved pointwise gradient and sharp Hessian
bounds establish genuine MemLp-infinity and finite RAW extended norms
BEFORE their toReal values are bounded. The constants 64 and 256 remain
independent of the cutoff and original flow.

These current-slice theorems do not infer joint space-time smoothness or a
time derivative from spatial analyticity. The material estimates, actual
finite instability producer and full Lemma 4.2 remain separate.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyExteriorSpatialRegularity
open Set MeasureTheory Euler Euler.PlanarDivCurl Euler.PlanarConvection
open scoped ENNReal

theorem field_differentiable_div_curl {q L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n N:ℕ} (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)):
    DifferentiableAt ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ) x ∧
    divergenceMap (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ) x)=0 ∧
    curlMap (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ) x)=0:=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  have hkN (k:ℕ) (hk:k∈s):k≤N:=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hsource (k:ℕ) (hk:k∈s) (j:Fin 4):
      HasFDerivAt (canonicalVelocity (μ k j)) (fderiv ℝ (canonicalVelocity (μ k j)) x) x ∧
      divergenceMap (fderiv ℝ (canonicalVelocity (μ k j)) x)=0 ∧
      curlMap (fderiv ℝ (canonicalVelocity (μ k j)) x)=0:=by
    have hsep:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax
      (Finset.mem_erase.mp hk).1.symm Z x hx (hcarrier k (hkN k hk) j)
    have hell:0<max (Scales.R L n) (Scales.R L k):=
      (Scales.R_pos L n).trans_le (le_max_left _ _)
    have hh:=OffSourceKernelDivCurl.hasFDerivAt_div_curl (hμ k (hkN k hk) j)
      aemeasurable_id (half_pos hell) hsep
    simp only [id_eq] at hh
    exact ⟨hh.2.1.differentiableAt.hasFDerivAt,hh.2.2.1,hh.2.2.2⟩
  have heField:HierarchyExteriorFiniteGradient.field q L N n ε μ=
      ∑k∈s,∑j:Fin 4,(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j):=by
    funext z
    simp only [HierarchyExteriorFiniteGradient.field,s,Finset.sum_apply,Pi.smul_apply]
  have hD:HasFDerivAt (HierarchyExteriorFiniteGradient.field q L N n ε μ)
      (∑k∈s,∑j:Fin 4,(Scales.Gamma q L k*ε j) • fderiv ℝ (canonicalVelocity (μ k j)) x) x:=by
    rw [heField]
    exact HasFDerivAt.sum (fun k hk=>HasFDerivAt.sum (fun j (_:j∈Finset.univ)=>
      (hsource k hk j).1.const_smul (Scales.Gamma q L k*ε j)))
  refine ⟨hD.differentiableAt,?_,?_⟩
  · rw [hD.fderiv,map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,(hsource k hk j).2.1,smul_zero]
  · rw [hD.fderiv,map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,(hsource k hk j).2.2,smul_zero]

theorem spatially_smooth {q L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n N:ℕ} (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (Z:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0):
    ContDiffOn ℝ (⊤:ℕ∞) (HierarchyExteriorFiniteGradient.field q L N n ε μ)
      (Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)) ∧
    (∀x∈Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n),
      divergenceMap (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ) x)=0 ∧
      curlMap (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ) x)=0):=by
  let S:Set Plane:=Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
  let V:Plane→Plane:=HierarchyExteriorFiniteGradient.field q L N n ε μ
  have hp (x:Plane) (hx:x∈S):=
    field_differentiable_div_curl (q:=q) hL hδ hδmax ε μ Z x hμ hcarrier (Metric.ball_subset_closedBall hx)
  have hDV:DifferentiableOn ℝ V S:=fun x hx=>(hp x hx).1.differentiableWithinAt
  have ha:=ExteriorComplexAnalytic.analyticOnNhd_conjugate Metric.isOpen_ball hDV
    (fun x hx=>(hp x hx).2.1) (fun x hx=>(hp x hx).2.2)
  refine ⟨?_,fun x hx=>(hp x hx).2⟩
  intro x hx
  have hF:ContDiffAt ℝ (⊤:ℕ∞) (fun z:Plane=>star (V z)) x:=(ha x hx).contDiffAt.restrict_scalars ℝ
  have hV:=Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hF
  change ContDiffAt ℝ (⊤:ℕ∞) (fun z:Plane=>star (star (V z))) x at hV
  simpa only [star_star] using hV.contDiffWithinAt


theorem gradient_essential_norm_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (Z:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0):
    let S:=Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
    let D:=fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ)
    MemLp D ⊤ ((volume:Measure Plane).restrict S) ∧
      eLpNorm D ⊤ ((volume:Measure Plane).restrict S)≤ENNReal.ofReal (64*Scales.h L^Scales.beta q) ∧
      eLpNorm D ⊤ ((volume:Measure Plane).restrict S)<⊤ ∧
      (eLpNorm D ⊤ ((volume:Measure Plane).restrict S)).toReal≤64*Scales.h L^Scales.beta q:=by
  dsimp only
  have hC:=(spatially_smooth (q:=q) (n:=n) hL hδ hδmax ε μ Z hμ hcarrier).1
  have hD:=(contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hC
  have hASM:=hD.2.continuousOn.aestronglyMeasurable (μ:=(volume:Measure Plane)) Metric.isOpen_ball.measurableSet
  have hbound:∀ᵐx ∂((volume:Measure Plane).restrict
      (Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))),
      ‖fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ) x‖≤64*Scales.h L^Scales.beta q:=by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (HierarchyExteriorFiniteGradient.gradient_bound hq hL hsep hδ hδmax hnN ε hε μ Z x
      hμ hpos hmass hcarrier (Metric.ball_subset_closedBall hx)).2.2
  have hraw:=eLpNormEssSup_le_of_ae_bound hbound
  rw [←eLpNorm_exponent_top] at hraw
  have hfinite:=hraw.trans_lt ENNReal.ofReal_lt_top
  have hc:0≤64*Scales.h L^Scales.beta q:=mul_nonneg (by norm_num)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  exact ⟨memLp_top_of_bound hASM _ hbound,hraw,hfinite,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw).trans_eq (ENNReal.toReal_ofReal hc)⟩

theorem hessian_essential_norm_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n+1≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ) (Z:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0):
    let S:=Metric.ball (Z+(Scales.R L (n+1):Plane)) (2*δ*Scales.R L (n+1))
    let D:=fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N (n+1) ε μ))
    let C:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    MemLp D ⊤ ((volume:Measure Plane).restrict S) ∧
      eLpNorm D ⊤ ((volume:Measure Plane).restrict S)≤ENNReal.ofReal C ∧
      eLpNorm D ⊤ ((volume:Measure Plane).restrict S)<⊤ ∧
      (eLpNorm D ⊤ ((volume:Measure Plane).restrict S)).toReal≤C:=by
  dsimp only
  have hC:=(spatially_smooth (q:=q) (n:=n+1) hL hδ hδmax ε μ Z hμ hcarrier).1
  have hD:=(contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hC
  have hD2:=(contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hD.2
  have hASM:=hD2.2.continuousOn.aestronglyMeasurable (μ:=(volume:Measure Plane)) Metric.isOpen_ball.measurableSet
  have hbound:∀ᵐx ∂((volume:Measure Plane).restrict
      (Metric.ball (Z+(Scales.R L (n+1):Plane)) (2*δ*Scales.R L (n+1)))),
      ‖fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N (n+1) ε μ)) x‖≤
        256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (HierarchyExteriorHessian.finite_field_hessian_bound hq hL hδ hδmax hnN ε hε μ Z x
      hμ hpos hmass hcarrier hx).2.2
  have hraw:=eLpNormEssSup_le_of_ae_bound
    (f:=fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N (n+1) ε μ))) hbound
  rw [←eLpNorm_exponent_top] at hraw
  have hfinite:=hraw.trans_lt ENNReal.ofReal_lt_top
  have hc:0≤256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  exact ⟨memLp_top_of_bound hASM _ hbound,hraw,hfinite,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw).trans_eq (ENNReal.toReal_ofReal hc)⟩

end EulerLean.Patch.HierarchyExteriorSpatialRegularity
