import EulerLean.Patch.TriggeredHierarchyEulerParameterFamily
import EulerLean.Patch.HierarchySourceInitialImpulse
import EulerLean.Patch.HierarchyVelocitySplitting

/-!
# Literal inclusive-cutoff data of the original triggered Euler family

Source printed69. The SAME selected evolution and its actual tags are
padded by zero beyond N, with all four original signs and radii retained.
Genuine disk classes and original joint AE measurability supply ordinary
Nat-indexed hierarchy inputs. Initial signed impulse zero is proved for
these SAME original tags; no equality with later quiet tags is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
open Set Filter MeasureTheory Euler Vortex
open QuietHierarchyEulerParameterFamily (Parameters Indices radii strengths)
open scoped ENNReal Topology

def initialTag (q L B:ℝ) {N:ℕ} (p:Parameters q L B N) (v:VortexState)
    (ψ:ℝ) (k:ℕ) (i:Fin 4):Plane→ℝ:=
  if hk:k≤N then TriggeredHierarchyInitialData.initialTag q L B p v ψ
    (⟨k,Nat.lt_succ_of_le hk⟩,i) else 0

def tag {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (v:VortexState)
    (e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ))
    (ψ:ℝ) (k:ℕ) (i:Fin 4):ℝ→Plane→ℝ:=
  if hk:k≤N then TriggeredHierarchyEulerParameterFamily.tag p v e ψ
    (⟨k,Nat.lt_succ_of_le hk⟩,i) else 0

theorem initial_partition {q L B:ℝ} {N:ℕ} (p:Parameters q L B N) (v:VortexState) (ψ:ℝ):
    TriggeredHierarchyInitialData.initial q L B p v ψ=
      HierarchyVelocitySplitting.density q L N ConfigurationField.strength (initialTag q L B p v ψ):=by
  classical
  funext x
  simp only [TriggeredHierarchyInitialData.initial,TranslatedDiskLp.finiteDensity,
    Fintype.sum_prod_type,HierarchyVelocitySplitting.density]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [strengths,initialTag,dif_pos (Nat.le_of_lt_succ k.isLt),
    TriggeredHierarchyInitialData.initialTag]

theorem properties {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ):
    let Ω:=(e ψ).vorticity
    let μ:=tag p v e ψ
    let μ₀:=initialTag q L B p v ψ
    Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω t))
      (e ψ).flow (e ψ).inverseFlow ∧
    Flow.ExactTransportOn 1 Ω (TriggeredHierarchyInitialData.initial q L B p v ψ) (e ψ).flow ∧
    MemLp (TriggeredHierarchyInitialData.initial q L B p v ψ) 1 volume ∧
    MemLp (TriggeredHierarchyInitialData.initial q L B p v ψ) ⊤ volume ∧
    TriggeredHierarchyInitialData.initial q L B p v ψ=
      HierarchyVelocitySplitting.density q L N ConfigurationField.strength μ₀ ∧
    (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ k i) (μ₀ k i) (e ψ).flow) ∧
    (∀k≤N,∀i:Fin 4,MemLp (μ₀ k i) 1 volume ∧ MemLp (μ₀ k i) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ₀ k i x) ∧ (∫x:Plane,μ₀ k i x)=1 ∧
      HasCompactSupport (μ₀ k i) ∧ AEStronglyMeasurable (Function.uncurry (μ k i))
        (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
    ∀k:ℕ,N<k→∀i:Fin 4,μ₀ k i=0 ∧ μ k i=0:=by
  dsimp only
  refine ⟨(he ψ).1,(he ψ).2.1,TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _,
    TranslatedDiskLp.memLp_finiteDensity _ _ _ _ _,initial_partition p v ψ,?_,?_,?_⟩
  · intro k i
    by_cases hk:k≤N
    · simpa only [tag,initialTag,dif_pos hk] using
        ((he ψ).2.2.2.2 (⟨k,Nat.lt_succ_of_le hk⟩,i)).1
    · intro t ht
      exact Eventually.of_forall (fun x=>by simp only [tag,initialTag,dif_neg hk,Pi.zero_apply])
  · intro k hk i
    have hDisk:initialTag q L B p v ψ k i=InitialClusterEnergy.translatedDensity
        (Scales.a q L k) (TriggeredHierarchyInitialData.centers q L B p v ψ
          (⟨k,Nat.lt_succ_of_le hk⟩,i)):=by
      funext x
      simp only [initialTag,dif_pos hk,TriggeredHierarchyInitialData.initialTag,radii,
        TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,sub_eq_add_neg]
    have hASM:AEStronglyMeasurable (Function.uncurry (tag p v e ψ k i))
        (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)):=by
      simpa only [tag,dif_pos hk] using
        ((he ψ).2.2.2.2 (⟨k,Nat.lt_succ_of_le hk⟩,i)).2.2.1
    refine ⟨?_,?_,?_,?_,?_,hASM⟩
    · rw [hDisk];exact InitialClusterEnergy.memLp_translatedDensity _ _ _
    · rw [hDisk];exact InitialClusterEnergy.memLp_translatedDensity _ _ _
    · exact Eventually.of_forall (fun x=>by rw [hDisk];exact
        (InitialClusterEnergy.translatedDensity_nonneg_le _ _ _).1)
    · rw [hDisk];exact InitialClusterEnergy.integral_translatedDensity (Scales.a_pos q L k) _
    · rw [hDisk];exact InitialClusterEnergy.hasCompactSupport_translatedDensity (Scales.a_pos q L k) _
  · intro k hk i
    simp only [initialTag,tag,dif_neg (Nat.not_le.mpr hk),and_self]

theorem initial_impulse {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ:ℝ) (k:ℕ) (hk:k≤N):
    let μ:=fun i:Fin 4=>tag p v e ψ k i 0
    let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L k*ConfigurationField.strength i) μ
    (∀i,Integrable (fun x:Plane=>μ i x • x) volume) ∧
      Integrable (fun x:Plane=>ω x • x) volume ∧ (∫x:Plane,ω x • x)=0:=by
  simpa only [tag,dif_pos hk] using
    HierarchySourceInitialImpulse.triggered p v he ψ ⟨k,Nat.lt_succ_of_le hk⟩

end EulerLean.Patch.TriggeredHierarchyFiniteTagDataC1
