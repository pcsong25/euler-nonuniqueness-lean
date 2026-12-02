import EulerLean.Patch.CanonicalPairCompanionSpatialBoundsC1
import EulerLean.Patch.NeutralPairSourceNorms
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The actual companion gradient and literal pair A on a whole convex region

Source PDF25,31--32,41--42. The SAME original transports and INITIAL
probability data give genuine spatial derivatives on EVERY point of the
honest convex receiving region before primary mean value controls the
cross-center quotient. Both raw L-infinity membership and finiteness are
derived before toReal and the literal NeutralPairSourceNorms.spatialNorm.

The ordinary receiving paths b are geometric query centers; no claim that
they are density centroids is made without the downstream identification.
No quotient, norm, field-jet, time regularity or concentration certificate
is input. Whole-region clearance is essential and remains honest geometry.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairCompanionConvexGradientC1
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped Topology ENNReal

theorem at_time {T:ℝ} {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀l,Flow.ExactTransportOn T (μ l) (μ₀ l) X)
    (h1:∀l,MemLp (μ₀ l) 1 volume) (hTop:∀l,MemLp (μ₀ l) ⊤ volume)
    (hpos:∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ l y)
    (hmass:∀l,(∫y:Plane,μ₀ l y)=1)
    {Γ ell r:ℝ} (hΓ:0≤Γ) (hell:0<ell) (hr:0<r)
    (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1) (P:Finset (Fin 4))
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (S:Set Plane) (hS:Convex ℝ S)
    (hgap:∀x∈S,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ l t y≠0→ell≤‖x-y‖)
    (b:Fin 2→ℝ→Plane) (hTube:∀j,Metric.closedBall (b j t) (2*r)⊆S) :
    let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P
    let C:=((Finset.univ\P).card:ℝ)*Γ/ell^2
    let N:=SourceExteriorNormIdentification.neighborhood (2*r) b t
    let Araw:=eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict N)
    (∀x∈S,DifferentiableAt ℝ (V t) x ∧ ‖fderiv ℝ (V t) x‖≤C) ∧
    ContinuousOn (fderiv ℝ (V t)) S ∧
    (∀x∈S,∀y∈S,‖V t x-V t y‖≤C*‖x-y‖ ∧ ‖V t x-V t y‖/‖x-y‖≤C) ∧
    MemLp (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict N) ∧
    Araw<⊤ ∧ Araw≤ENNReal.ofReal C ∧ Araw.toReal≤C ∧
    NeutralPairSourceNorms.spatialNorm r b V t≤C := by
  let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P
  let C:=((Finset.univ\P).card:ℝ)*Γ/ell^2
  let N:=SourceExteriorNormIdentification.neighborhood (2*r) b t
  let Araw:=eLpNorm (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict N)
  have hC:0≤C:=div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΓ) (sq_nonneg ell)
  have hAll (x:Plane) (hx:x∈S):=CanonicalPairCompanionSpatialBoundsC1.at_time hflow μ μ₀
    htr h1 hTop hpos hmass hΓ hell ε hε P t ht x (hgap x hx)
  have hPoint (x:Plane) (hx:x∈S):DifferentiableAt ℝ (V t) x ∧ ‖fderiv ℝ (V t) x‖≤C:=
    ⟨(hAll x hx).2.2.1.differentiableAt,(hAll x hx).2.2.2.2.2.1⟩
  have hCont:ContinuousOn (fderiv ℝ (V t)) S:=fun x hx=>
    ((hAll x hx).2.1.continuousAt_fderiv (by simp)).continuousWithinAt
  have hLip (x:Plane) (hx:x∈S) (y:Plane) (hy:y∈S):‖V t x-V t y‖≤C*‖x-y‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(hPoint z hz).1)
      (fun z hz=>(hPoint z hz).2) hy hx
  have hQuot (x:Plane) (hx:x∈S) (y:Plane) (hy:y∈S):‖V t x-V t y‖/‖x-y‖≤C:=by
    by_cases he:x=y
    · subst y
      simpa only [sub_self,norm_zero,div_zero] using hC
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mpr (hLip x hx y hy)
  have hClosed (j:Fin 2):ContinuousOn (fderiv ℝ (V t)) (Metric.closedBall (b j t) (2*r)):=
    hCont.mono (hTube j)
  have hRawFinite:Araw<⊤:=by
    dsimp only [Araw,N,SourceExteriorNormIdentification.neighborhood]
    rw [CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq (by positivity:0<2*r) hClosed]
    exact ENNReal.coe_lt_top
  have hN:MeasurableSet N:=(isOpen_iUnion (fun _=>Metric.isOpen_ball)).measurableSet
  have hOpen:ContinuousOn (fderiv ℝ (V t)) N:=
    ContinuousOn.iUnion_of_isOpen (fun j=>(hClosed j).mono Metric.ball_subset_closedBall)
      (fun _=>Metric.isOpen_ball)
  have hMem:MemLp (fderiv ℝ (V t)) ⊤ ((volume:Measure Plane).restrict N):=
    ⟨hOpen.aestronglyMeasurable hN,hRawFinite⟩
  have hRaw:Araw≤ENNReal.ofReal C:=by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem hN] with x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp hx
    exact (hPoint x (hTube j (Metric.ball_subset_closedBall hj))).2
  have hReal:Araw.toReal≤C:=ENNReal.toReal_le_of_le_ofReal hC hRaw
  refine ⟨hPoint,hCont,fun x hx y hy=>⟨hLip x hx y hy,hQuot x hx y hy⟩,
    hMem,hRawFinite,hRaw,hReal,?_⟩
  change max Araw.toReal (‖V t (b 0 t)-V t (b 1 t)‖/‖b 0 t-b 1 t‖)≤C
  exact max_le hReal (hQuot _ (hTube 0 (Metric.mem_closedBall_self (by positivity)))
    _ (hTube 1 (Metric.mem_closedBall_self (by positivity))))

end EulerLean.Patch.CanonicalPairCompanionConvexGradientC1
