import EulerLean.Patch.QuietHierarchyInitialCarrier
import EulerLean.Patch.HierarchyVelocitySplitting

/-!
# Literal inclusive-cutoff data of the SAME finite quiet family

Source PDF21,28--32,68--69. Primary finite product/range reindexing
identifies the actual finite initial disk sum with the original inclusive
Nat hierarchy, retaining ALL four signed Gamma-weighted components.
The SAME selected Euler maps and literal inverse-composed tags supply
all original-flow inputs of the all-quiet prefix consumer. Genuine disk
norms, nonnegativity, mass and compact support precede their use; joint
AE measurability is transferred from the actual finite tags. Padding is
literally zero beyond N. No new map/factory, desired partition, current
norm, stopped geometry, reference identity or continuation is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.QuietHierarchyFiniteTagDataC1
open Set Filter MeasureTheory Euler Vortex
open QuietHierarchyEulerParameterFamily QuietHierarchyInitialCarrier
open scoped ENNReal Topology

theorem initial_partition {q L B:ℝ} {N:ℕ} (p:Parameters q L B N):
    initial q L B p=HierarchyVelocitySplitting.density q L N ConfigurationField.strength
      (initialTag q L B p):=by
  classical
  funext x
  simp only [initial,TranslatedDiskLp.finiteDensity,Fintype.sum_prod_type,
    HierarchyVelocitySplitting.density]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [radii,strengths,initialTag,dif_pos (Nat.le_of_lt_succ k.isLt)]

theorem properties {q L B δ:ℝ} {N:ℕ} {hq:1<q}
    {e:∀p:Parameters q L B N,LagrangianEulerEvolution q hq (initial q L B p)}
    (he:TagData e) (hPrefix:PrefixData e δ) (p:Parameters q L B N):
    let Ω:=(e p).vorticity
    let μ:=tag e p
    let μ₀:=initialTag q L B p
    Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω t))
      (e p).flow (e p).inverseFlow ∧
    Flow.ExactTransportOn 1 Ω (initial q L B p) (e p).flow ∧
    MemLp (initial q L B p) 1 volume ∧ MemLp (initial q L B p) ⊤ volume ∧
    initial q L B p=HierarchyVelocitySplitting.density q L N ConfigurationField.strength μ₀ ∧
    (∀k:ℕ,∀j:Fin 4,Flow.ExactTransportOn 1 (μ k j) (μ₀ k j) (e p).flow) ∧
    (∀k≤N,∀j:Fin 4,MemLp (μ₀ k j) 1 volume ∧ MemLp (μ₀ k j) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ₀ k j x) ∧ (∫x:Plane,μ₀ k j x)=1 ∧
      HasCompactSupport (μ₀ k j) ∧ AEStronglyMeasurable (Function.uncurry (μ k j))
        (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
    ∀k:ℕ,N<k→∀j:Fin 4,μ₀ k j=0 ∧ μ k j=0:=by
  refine ⟨(he p).1,(he p).2.1,TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _,
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _,initial_partition p,hPrefix.1 p,?_,?_⟩
  · intro k hk j
    have hDisk:initialTag q L B p k j=InitialClusterEnergy.translatedDensity
        (Scales.a q L k) (centers q L B p (⟨k,Nat.lt_succ_of_le hk⟩,j)):=by
      funext x
      simp only [initialTag,dif_pos hk,TranslatedDiskLp.density,
        InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
    have hASM:AEStronglyMeasurable (Function.uncurry (tag e p k j))
        (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)):=by
      simpa only [tag,dif_pos hk,radii] using
        ((he p).2.2.2.2 (⟨k,Nat.lt_succ_of_le hk⟩,j)).2.2.1
    refine ⟨?_,?_,?_,?_,?_,hASM⟩
    · rw [hDisk]
      exact InitialClusterEnergy.memLp_translatedDensity _ _ _
    · rw [hDisk]
      exact InitialClusterEnergy.memLp_translatedDensity _ _ _
    · exact Eventually.of_forall (fun x=>by rw [hDisk];exact
        (InitialClusterEnergy.translatedDensity_nonneg_le _ _ _).1)
    · rw [hDisk]
      exact InitialClusterEnergy.integral_translatedDensity (Scales.a_pos q L k) _
    · rw [hDisk]
      exact InitialClusterEnergy.hasCompactSupport_translatedDensity (Scales.a_pos q L k) _
  · intro k hk j
    simp [initialTag,tag,Nat.not_le.mpr hk]

end EulerLean.Patch.QuietHierarchyFiniteTagDataC1
