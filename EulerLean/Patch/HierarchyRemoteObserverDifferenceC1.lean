import EulerLean.Patch.HierarchyRemoteObserverNormalizedC1
import EulerLean.Patch.HierarchyNthSourceGradientClock

/-!
# Actual two-history fine-patch observer with both original cutoffs

Source printed51 permits an absolute estimate of the finite-PATCH
observer terms at the distinguished index. Each original history keeps
its OWN finite remote field and cutoff. Actual weighted rows precede
the norm difference, whose variance factor is the existing literal sum
of BOTH physical variances divided by original a_n squared.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyRemoteObserverDifferenceC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

theorem at_time {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64)
    {n:ℕ} {N:Fin 2→ℕ} (hnN:∀h,n+1≤N h) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ h m i x)
    (hmass:∀h m,m≤N h→∀i,(∫x:Plane,μ₀ h m i x)=1)
    {k:ℕ} (hkn:k≤n+1) (t:ℝ) (ht:∀h,t∈Icc (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t x=0):
    let F:=fun h=>HierarchyExteriorFiniteGradient.field q L (N h) (n+1) ε (fun m i=>μ h m i t)
    let b:=fun h i=>center (μ h (n+1) i t)
    let E:=fun h=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ h (n+1) i t x • F h x)-
      SourceRigidResidual.mean (fun i=>F h (b h i))
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L (n+1)
      (fun i=>μ 0 (n+1) i t) (fun i=>μ 1 (n+1) i t)
    (∀h i,Integrable (fun x:Plane=>μ h (n+1) i t x • x) volume ∧
      Integrable (fun x:Plane=>μ h (n+1) i t x • F h x) volume ∧
      Integrable (fun x:Plane=>μ h (n+1) i t x*‖x-b h i‖^2) volume) ∧ 0≤V ∧
    (Scales.tau q L (n+1)/Scales.R L k)*‖E 0-E 1‖≤
      64*(Scales.eta q L (n+1))^2*Scales.positionRatio q L (n+1)^4*V:=by
  dsimp only
  let F:=fun h=>HierarchyExteriorFiniteGradient.field q L (N h) (n+1) ε (fun m i=>μ h m i t)
  let b:=fun h i=>center (μ h (n+1) i t)
  let E:=fun h=>SourceRigidResidual.mean (fun i=>∫x:Plane,μ h (n+1) i t x • F h x)-
    SourceRigidResidual.mean (fun i=>F h (b h i))
  let Vh:=fun h=>(∑i:Fin 4,variance (μ h (n+1) i t))/(Scales.a q L (n+1))^2
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L (n+1)
    (fun i=>μ 0 (n+1) i t) (fun i=>μ 1 (n+1) i t)
  let C:=64*(Scales.eta q L (n+1))^2*Scales.positionRatio q L (n+1)^4
  have hData (h:Fin 2):=HierarchyRemoteObserverNormalizedC1.at_time hq hL hδ hδmax (hnN h) ε hε
    (hflow h) (μ h) (μ₀ h) (htr h) (h1 h) (hTop h) (hpos h) (hmass h) hkn t (ht h) (Z h) (hcarrier h)
  have hV:V=Vh 0+Vh 1:=by
    dsimp only [V,Vh,HierarchyNthSourceGradientClock.varianceFactor]
    rw [add_div]
  refine ⟨fun h i=>(hData h).1 i,?_,?_⟩
  · change 0≤V
    rw [hV]
    exact add_nonneg (hData 0).2.1 (hData 1).2.1
  · change (Scales.tau q L (n+1)/Scales.R L k)*‖E 0-E 1‖≤C*V
    calc
      _≤(Scales.tau q L (n+1)/Scales.R L k)*(‖E 0‖+‖E 1‖):=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _)
          (div_pos (Scales.tau_pos q L (n+1)) (Scales.R_pos L k)).le
      _=(Scales.tau q L (n+1)/Scales.R L k)*‖E 0‖+
          (Scales.tau q L (n+1)/Scales.R L k)*‖E 1‖:=mul_add _ _ _
      _≤C*Vh 0+C*Vh 1:=add_le_add (hData 0).2.2 (hData 1).2.2
      _=C*V:=by rw [hV,mul_add]

end EulerLean.Patch.HierarchyRemoteObserverDifferenceC1
