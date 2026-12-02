import EulerLean.Patch.HierarchyMaterialSpatialNorm
import EulerLean.Patch.TransportedHierarchyExterior

/-!
# Every-time material-integral norms from the original transported tags

Source: Definition4.1 and the fixed-time integral in(4.3), PDF pages28--32.
The SAME original RLF and exact component transports derive current L1,
L-infinity membership, nonnegativity and unit mass from initial data at
EVERY closed time. The true stopped OPEN essential-support condition then
gives the active carriers before the material-integral estimate is used.

No current density norm, height, velocity decomposition, nonself bound,
material norm or derivative is assumed. The current same-index geometric
pole gaps and actual frozen point choices are legitimate stopped-regime
inputs. The phase-dependent point set may vary arbitrarily in time because
the conclusion is a spatial norm at each time, including both endpoints.
The rate retains the literal canonical TOTAL density. No equality between
an arbitrary transporting velocity and that canonical field is inferred.

The original derivative row's raw extended norm is finite BEFORE toReal.
This theorem does not assert joint temporal measurability, a material-time
derivative, joint space-time C-infinity or the full source Lemma4.2.
-/

noncomputable section
namespace EulerLean.Patch.TransportedHierarchyMaterial
open Set MeasureTheory Euler
open scoped ENNReal

theorem spatial_norms {T q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<c) (hc1:c≤1) {n N:ℕ} (hnN:n≤N)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htransport:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (hpos₀:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ₀ k j y)
    (hmass₀:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (Z:ℝ→Plane)
    (b:ℝ→Fin 4→Plane) (P:ℝ→Finset (Fin 4)) (i:Fin 4)
    (hsupport:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,
      SourceEssentialSupport.essentialSupport (μ k j t)⊆
        Metric.ball (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k))
    (hbi:∀t∈Icc (0:ℝ) T,b t i∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀t∈Icc (0:ℝ) T,∀j∈(P t).erase i,c*Scales.d q L n≤‖b t i-b t j‖)
    (hpatch:∀t∈Icc (0:ℝ) T,∀j∈Finset.univ\P t,∀ᵐy ∂(volume:Measure Plane),
      μ n j t y≠0→c*Scales.d q L n≤‖b t i-y‖)
    (hsame:∀t∈Icc (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy ∂(volume:Measure Plane),μ k l t y≠0→
        ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖):
    ∀t∈Icc (0:ℝ) T,
      let S:=Metric.ball (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
      let F:=HierarchyMaterialFiniteRate.rate q L N n ε (fun k j=>μ k j t) (b t) (P t) i
      let C:=(131072/c)*Scales.h L^(2*Scales.beta q-1)
      AEStronglyMeasurable F ((volume:Measure Plane).restrict S) ∧
        MemLp F ⊤ ((volume:Measure Plane).restrict S) ∧
        eLpNorm F ⊤ ((volume:Measure Plane).restrict S)≤ENNReal.ofReal C ∧
        eLpNorm F ⊤ ((volume:Measure Plane).restrict S)<⊤ ∧
        (eLpNorm F ⊤ ((volume:Measure Plane).restrict S)).toReal≤C:=by
  intro t ht
  have hp (k:ℕ) (hk:k≤N) (j:Fin 4):
      MemLp (μ k j t) 1 volume ∧ MemLp (μ k j t) ⊤ volume ∧
        (∀ᵐy ∂(volume:Measure Plane),0≤μ k j t y) ∧ (∫y:Plane,μ k j t y)=1:=by
    have hInv:=hflow.inverse_at t ht
    have hback:μ k j t=ᵐ[volume](μ₀ k j)∘Y t:=
      (hInv.transport_iff (μ k j t) (μ₀ k j)).mp (htransport k hk j t ht)
    have hp:=ActiveTransportTransfer.properties_of_original_transport hInv (htransport k hk j t ht)
      (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos₀ k hk j)
    exact ⟨(memLp_congr_ae hback).mpr ((h1 k hk j).comp_measurePreserving hInv.inverse_measurePreserving),
      (memLp_congr_ae hback).mpr ((hTop k hk j).comp_measurePreserving hInv.inverse_measurePreserving),
      hp.2.1,hp.2.2.trans (hmass₀ k hk j)⟩
  have hcarrier (k:ℕ) (hk:k≤N) (j:Fin 4):
      ∀ᵐy ∂(volume:Measure Plane),
        y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0:=by
    have hz:=SourceEssentialSupport.ae_zero_outside (hp k hk j).1.aestronglyMeasurable
      (hp k hk j).2.2.1
    filter_upwards [hz] with y hy hout
    apply hy
    intro hmem
    exact hout (Metric.ball_subset_closedBall (hsupport t ht k hk j hmem))
  exact HierarchyMaterialSpatialNorm.essential_norm_bound hq hL hsep hδ hδmax hc hc1 hnN
    ε hε (fun k j=>μ k j t) (b t) (P t) i (Z t)
    (fun k hk j=>(hp k hk j).1) (fun k hk j=>(hp k hk j).2.1)
    (fun k hk j=>(hp k hk j).2.2.1) (fun k hk j=>(hp k hk j).2.2.2)
    hcarrier (hbi t ht) (hpoint t ht) (hpatch t ht) (hsame t ht)

end EulerLean.Patch.TransportedHierarchyMaterial
