import EulerLean.Patch.HierarchySourceMeanEquationC1
import EulerLean.Patch.HierarchyMeanEndpointAlgebra

/-!
# Actual original-time endpoint equation with the manuscript signs

Source printed50,(5.16). The actual source mean equation first derives
all weighted source averages and genuine interior jets from original
canonical transport. The proved finite partition then separates the
internal/lower/two-endpoint/upper terms through the ORIGINAL cutoff.
No centroid jet, endpoint velocity law, tail or crossing is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMeanEndpointEquationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex
open scoped ENNReal Topology

theorem at_time {T q L:ℝ} (hT:0<T) {N:ℕ} (ε:Fin 4→ℝ)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀m≤N,∀i,Flow.ExactTransportOn T (μ m i) (μ₀ m i) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀m≤N,∀i,MemLp (μ₀ m i) 1 volume)
    (hTop:∀m≤N,∀i,MemLp (μ₀ m i) ⊤ volume)
    (hCS:∀m≤N,∀i,HasCompactSupport (μ₀ m i))
    (hμ:∀m≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ m i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
    let u:=fun j=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ m i t) j
    let c:=fun m s=>SourceRigidResidual.mean (fun i=>centroid (μ m i) s)
    let C:=fun m j=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ m i t x • u j x)
    (∀m≤N,∀i,∀j≤N,Integrable (fun x:Plane=>μ m i t x • u j x) volume) ∧
    (∀m≤N,HasDerivAt (c m) (∑j∈Finset.range (N+1),C m j) t) ∧
    ∀k n:ℕ,k<n→n≤N→HasDerivAt (fun s=>c k s-c n s)
      (C k k-C n n+(∑j∈(Finset.range n).erase k,(C k j-C n j))-C n k+C k n+
        ∑j∈Finset.Ico (n+1) (N+1),(C k j-C n j)) t :=by
  dsimp only
  classical
  let u:=fun j=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ m i t) j
  let c:=fun m s=>SourceRigidResidual.mean (fun i=>centroid (μ m i) s)
  let C:=fun m j=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ m i t x • u j x)
  obtain ⟨hRows,hMean⟩:=HierarchySourceMeanEquationC1.at_time hT ε hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hCS hμ t ht
  refine ⟨hRows,hMean,?_⟩
  intro k n hkn hnN
  have hh:HasDerivAt (fun s=>c k s-c n s)
      (∑j∈Finset.range (N+1),(C k j-C n j)) t:=by
    simpa only [Finset.sum_sub_distrib,c,C,u,Pi.sub_apply] using!
      (hMean k (hkn.le.trans hnN)).sub (hMean n hnN)
  rw [HierarchyMeanEndpointAlgebra.endpoint_split C hkn hnN] at hh
  exact hh

end EulerLean.Patch.HierarchyMeanEndpointEquationC1
