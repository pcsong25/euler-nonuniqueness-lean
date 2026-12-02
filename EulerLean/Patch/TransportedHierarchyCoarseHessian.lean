import EulerLean.Patch.HierarchyExteriorCoarseHessian
import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Every-time coarse Hessians of the original transported hierarchy

Source: PDF pages 28--32, the all-index Hessian estimate (4.1).
The original arbitrary-velocity MP invertible RLF transports each initial
integrable nonnegative probability. Actual transport derives the current
L1, positivity and mass at EVERY closed time. True essential support in
the current localization balls then derives the actual AE carriers.

The SAME finite canonical exterior has its genuine spatial Hessian and
raw finite top norm bounded by 256*h^beta*R_n^(nu-3), for EVERY n<=N,
including n=0. Neither current certificates nor a derivative estimate
is an input. This proves no joint time regularity or material derivative.
-/

noncomputable section
namespace EulerLean.Patch.TransportedHierarchyCoarseHessian
open Set MeasureTheory Euler
open scoped ENNReal

theorem spatial_bounds {T q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) (N:ℕ)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htransport:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1:∀k≤N,∀j,Integrable (μ₀ k j) volume)
    (hpos₀:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ₀ k j y)
    (hmass₀:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (Z:ℝ→Plane)
    (hsupport:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,
      SourceEssentialSupport.essentialSupport (μ k j t)⊆
        Metric.ball (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)):
    ∀t∈Icc (0:ℝ) T,∀n≤N,
      let S:=Metric.ball (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
      let V:=HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
      let D:=fderiv ℝ (fderiv ℝ V)
      let C:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
      (∀x∈S,DifferentiableAt ℝ (fderiv ℝ V) x ∧ ‖D x‖≤C) ∧
        MemLp D ⊤ ((volume:Measure Plane).restrict S) ∧
        eLpNorm D ⊤ ((volume:Measure Plane).restrict S)≤ENNReal.ofReal C ∧
        eLpNorm D ⊤ ((volume:Measure Plane).restrict S)<⊤ ∧
        (eLpNorm D ⊤ ((volume:Measure Plane).restrict S)).toReal≤C:=by
  intro t ht n hn
  dsimp only
  have hp (k:ℕ) (hk:k≤N) (j:Fin 4):
      Integrable (μ k j t) volume ∧ (∀ᵐy ∂(volume:Measure Plane),0≤μ k j t y) ∧
      (∫y:Plane,μ k j t y)=1:=by
    obtain ⟨hi,hpos,hmass⟩:=ActiveTransportTransfer.properties_of_original_transport
      (hflow.inverse_at t ht) (htransport k hk j t ht) (h1 k hk j) (hpos₀ k hk j)
    exact ⟨hi,hpos,hmass.trans (hmass₀ k hk j)⟩
  have hcarrier (k:ℕ) (hk:k≤N) (j:Fin 4):
      ∀ᵐy ∂(volume:Measure Plane),
        y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0:=by
    have hz:=SourceEssentialSupport.ae_zero_outside (hp k hk j).1.aestronglyMeasurable
      (hp k hk j).2.1
    filter_upwards [hz] with y hy hout
    apply hy
    intro hmem
    exact hout (Metric.ball_subset_closedBall (hsupport t ht k hk j hmem))
  have hnorm:=HierarchyExteriorCoarseHessian.hessian_essential_norm_bound hq hL hδ hδmax hn
    ε hε (fun k j=>μ k j t) (Z t) (fun k hk j=>(hp k hk j).1)
    (fun k hk j=>(hp k hk j).2.1) (fun k hk j=>(hp k hk j).2.2) hcarrier
  refine ⟨?_,hnorm⟩
  intro x hx
  have hb:=HierarchyExteriorCoarseHessian.finite_field_hessian_bound hq hL hδ hδmax hn ε hε
    (fun k j=>μ k j t) (Z t) x (fun k hk j=>(hp k hk j).1)
    (fun k hk j=>(hp k hk j).2.1) (fun k hk j=>(hp k hk j).2.2) hcarrier hx
  exact ⟨hb.2.1.differentiableAt,hb.2.2⟩

end EulerLean.Patch.TransportedHierarchyCoarseHessian
