import EulerLean.Patch.HierarchyExteriorHessian
import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Spatial exterior estimates from the original transported hierarchy

Source: PDF pages 28--31, Definition 4.1(1), (4.1) and the sharp Hessian
part (4.2). The SAME arbitrary-velocity original RLF transports every
normalized component. Its actual MP inverse and exact transport derive
EVERY closed-time L1 membership, nonnegativity and unit mass from initial
data. Genuine measure essential-support localization then gives the
actual AE carriers before any off-source derivative theorem is applied.

Consequently the LITERAL finite other-index canonical field has gradient
bounded by 64*h^beta on the doubled closed receiving ball and its actual
Hessian is bounded by 256*h^beta*R_(n-1)^(nu-3) on the open ball at positive
observed index n. Both actual derivatives are differentiable as stated.
The constants precede every cutoff, time, history and original flow.

No current norm/mass, derivative, speed, initial L-infinity certificate,
exterior regularity or PDE-rate hypothesis is supplied. The current
localization is the legitimate common stopped-regime hypothesis, not a
conclusion about the unconstructed finite instability family. Joint
space-time C-infinity and the material estimates remain separate.
-/

noncomputable section
namespace EulerLean.Patch.TransportedHierarchyExterior
open Set MeasureTheory Euler
open scoped ENNReal

theorem spatial_bounds {T q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64) (N:ℕ)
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
    ∀t∈Icc (0:ℝ) T,
      (∀n≤N,∀x∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n),
        DifferentiableAt ℝ (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)) x ∧
        ‖fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)) x‖≤
          64*Scales.h L^Scales.beta q) ∧
      (∀n,n+1≤N→∀x∈Metric.ball (Z t+(Scales.R L (n+1):Plane)) (2*δ*Scales.R L (n+1)),
        DifferentiableAt ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N (n+1) ε
          (fun k j=>μ k j t))) x ∧
        ‖fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N (n+1) ε
          (fun k j=>μ k j t))) x‖≤256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)):=by
  intro t ht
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
  constructor
  · intro n hn x hx
    have hb:=HierarchyExteriorFiniteGradient.gradient_bound hq hL hsep hδ hδmax hn ε hε
      (fun k j=>μ k j t) (Z t) x (fun k hk j=>(hp k hk j).1)
      (fun k hk j=>(hp k hk j).2.1) (fun k hk j=>(hp k hk j).2.2) hcarrier hx
    exact ⟨hb.2.1.differentiableAt,hb.2.2⟩
  · intro n hn x hx
    have hb:=HierarchyExteriorHessian.finite_field_hessian_bound hq hL hδ hδmax hn ε hε
      (fun k j=>μ k j t) (Z t) x (fun k hk j=>(hp k hk j).1)
      (fun k hk j=>(hp k hk j).2.1) (fun k hk j=>(hp k hk j).2.2) hcarrier hx
    exact ⟨hb.2.1.differentiableAt,hb.2.2⟩

end EulerLean.Patch.TransportedHierarchyExterior
