import EulerLean.Patch.HierarchyMeanEndpointEquationC1
import EulerLean.Patch.HierarchyAlignedPositions

/-!
# Actual two-history aligned mean endpoint jets on the original clock

Source printed50,(5.16). Each original flow supplies its OWN weighted
source averages and endpoint jet through its OWN cutoff. The actual
aligned unsigned means are differentiated only afterward. Composition
with tau_n*s gives the literal original normalized-clock derivative;
no unequal upper tails, initial data or histories are identified.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAlignedMeanEndpointEquationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex
open scoped ENNReal Topology

theorem source_data {q L T:ℝ} (hT:0<T) {H:Fin 2→ℝ} (hTH:∀h,T≤H h)
    {N:Fin 2→ℕ} {k n:ℕ} (hkn:k<n) (hnN:∀h,n≤N h) (ε:Fin 4→ℝ)
    {Ω:Fin 2→ℝ→Plane→ℝ} {Ω₀:Fin 2→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn (H h) (Ω h) (Ω₀ h) (X h))
    (hΩ1:∀h,MemLp (Ω₀ h) 1 volume) (hΩTop:∀h,MemLp (Ω₀ h) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (hInit:∀h,Ω₀ h=ᵐ[volume] HierarchyVelocitySplitting.density q L (N h) ε (μ₀ h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hCS:∀h m,m≤N h→∀i,HasCompactSupport (μ₀ h m i))
    (hμ:∀h m,m≤N h→∀i,AEStronglyMeasurable (Function.uncurry (μ h m i))
      (((volume:Measure ℝ).restrict (Icc 0 (H h))).prod (volume:Measure Plane))):
    let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ h m i t) j
    let c:=fun h m s=>SourceRigidResidual.mean (fun i=>centroid (μ h m i) s)
    let C:=fun h m j t=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ h m i t x • u h j t x)
    let W:=fun h t=>C h k k t-C h n n t+
      (∑j∈(Finset.range n).erase k,(C h k j t-C h n j t))-C h n k t+C h k n t+
        ∑j∈Finset.Ico (n+1) (N h+1),(C h k j t-C h n j t)
    let r:=fun s=>HierarchyAlignedPositions.alignedCenterDifference L
      (fun h m i=>centroid (μ h m i) s) n k
    (∀t∈Ioo (0:ℝ) T,
      (∀h m,m≤N h→∀i j,j≤N h→Integrable (fun x:Plane=>μ h m i t x • u h j t x) volume) ∧
      (∀h m,m≤N h→HasDerivAt (c h m) (∑j∈Finset.range (N h+1),C h m j t) t) ∧
      (∀h,HasDerivAt (fun s=>c h k s-c h n s) (W h t) t) ∧
      HasDerivAt r ((Scales.R L k)⁻¹ • (W 0 t-W 1 t)) t) ∧
    ∀s:ℝ,Scales.tau q L n*s∈Ioo (0:ℝ) T→
      HasDerivAt (fun z=>r (Scales.tau q L n*z))
        ((Scales.tau q L n/Scales.R L k) • (W 0 (Scales.tau q L n*s)-W 1 (Scales.tau q L n*s))) s:=by
  dsimp only
  let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L ε (fun m i=>μ h m i t) j
  let c:=fun h m s=>SourceRigidResidual.mean (fun i=>centroid (μ h m i) s)
  let C:=fun h m j t=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ h m i t x • u h j t x)
  let W:=fun h t=>C h k k t-C h n n t+
    (∑j∈(Finset.range n).erase k,(C h k j t-C h n j t))-C h n k t+C h k n t+
      ∑j∈Finset.Ico (n+1) (N h+1),(C h k j t-C h n j t)
  let r:=fun s=>HierarchyAlignedPositions.alignedCenterDifference L
    (fun h m i=>centroid (μ h m i) s) n k
  have hOwn (h:Fin 2) (t:ℝ) (ht:t∈Ioo (0:ℝ) T):=
    HierarchyMeanEndpointEquationC1.at_time (hT.trans_le (hTH h)) ε (hflow h) (hΩtr h)
      (hΩ1 h) (hΩTop h) (μ h) (μ₀ h) (htr h) (hInit h) (h1 h) (hTop h) (hCS h) (hμ h)
      t ⟨ht.1,ht.2.trans_le (hTH h)⟩
  have hBranch (h:Fin 2) (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      HasDerivAt (fun s=>c h k s-c h n s) (W h t) t:=
    (hOwn h t ht).2.2 k n hkn (hnN h)
  have hr:r=(fun s=>(Scales.R L k)⁻¹ • ((c 0 k s-c 0 n s)-(c 1 k s-c 1 n s))):=by
    funext s
    change (Scales.R L k)⁻¹ • ((c 0 k s-c 1 k s)-(c 0 n s-c 1 n s))=_
    exact congrArg (fun z=>(Scales.R L k)⁻¹ • z) (sub_sub_sub_comm _ _ _ _)
  have hPhysical (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      HasDerivAt r ((Scales.R L k)⁻¹ • (W 0 t-W 1 t)) t:=by
    rw [hr]
    simpa only [Pi.smul_apply,Pi.sub_apply] using!
      ((hBranch 0 t ht).sub (hBranch 1 t ht)).const_smul (Scales.R L k)⁻¹
  refine ⟨fun t ht=>⟨fun h=>(hOwn h t ht).1,fun h=>(hOwn h t ht).2.1,
    fun h=>hBranch h t ht,hPhysical t ht⟩,?_⟩
  intro s hs
  have hTime:HasDerivAt (fun z:ℝ=>Scales.tau q L n*z) (Scales.tau q L n) s:=by
    simpa only [mul_one,id_eq] using! (hasDerivAt_id s).const_mul (Scales.tau q L n)
  have hh:=(hPhysical (Scales.tau q L n*s) hs).scomp s hTime
  simpa only [smul_smul,div_eq_mul_inv] using! hh

end EulerLean.Patch.HierarchyAlignedMeanEndpointEquationC1
