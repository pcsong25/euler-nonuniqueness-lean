import EulerLean.Patch.OriginalFiniteFamilyData
import EulerLean.Patch.LocalizedSignedPatchTest

/-! The literal finite signed partition on the ORIGINAL stored inverse.
No pointwise partition certificate or replacement flow is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFiniteFamilyPartition
open Set Filter MeasureTheory Euler Vortex Scales Compactness
open OriginalAmplificationState OriginalFiniteFamilyData
open scoped ENNReal Topology

theorem tag_eq_pullback {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (k : ℕ) (hk : k≤N) (i : Fin 4) (t : ℝ) (x : Plane) :
    f.tags ψ (branchMode κ) k i t x=TranslatedDiskLp.density (a s.q s.L k) (paddedCenters f ψ κ k i)
      ((evolution f ψ κ).inverseFlow t x) := by
  cases κ <;> simp [FiniteFamily.tags,branchMode,paddedCenters,hk,evolution,
    QuietHierarchyInitialCarrier.tag,TriggeredHierarchyFiniteTagDataC1.tag,
    TriggeredHierarchyEulerParameterFamily.tag,FiniteDiskEulerContinuity.tag,QuietHierarchyEulerParameterFamily.radii]

theorem tag_transport {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (k : ℕ) (hk : k≤N) (i : Fin 4) :
    Flow.ExactTransport (f.tags ψ (branchMode κ) k i)
      (TranslatedDiskLp.density (a s.q s.L k) (paddedCenters f ψ κ k i)) (evolution f ψ κ).flow := by
  apply (Flow.exactTransport_iff_eulerian (evolution f ψ κ).regularLagrangianFlow.inverse_at).mpr
  intro t _
  exact Eventually.of_forall (fun x=>tag_eq_pullback f ψ κ k hk i t x)

theorem total_transport {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) :
    Flow.ExactTransport ((evolution f ψ κ).vorticity)
      (SignedHierarchyData.finiteDatum s.q s.L (N+1) (paddedCenters f ψ κ)) (evolution f ψ κ).flow := by
  rw [←datum_eq_finiteDatum]
  exact (evolution f ψ κ).exactTransport

theorem at_time {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    f.vorticities ψ (branchMode κ) t=ᵐ[volume] (fun x=>∑ k∈Finset.range (N+1),∑ i:Fin 4,
      (Gamma s.q s.L k*ConfigurationField.strength i)*f.tags ψ (branchMode κ) k i t x) := by
  have he : (evolution f ψ κ).vorticity t=ᵐ[volume]
      (initialDatum f ψ κ ∘ (evolution f ψ κ).inverseFlow t) :=
    (((evolution f ψ κ).regularLagrangianFlow.inverse_at t ht).transport_iff _ _).mp
      ((evolution f ψ κ).exactTransport t ht)
  rw [evolution_vorticity] at he
  filter_upwards [he] with x hx
  rw [hx,Function.comp_apply]
  trans SignedHierarchyData.finiteDatum s.q s.L (N+1) (paddedCenters f ψ κ)
    ((evolution f ψ κ).inverseFlow t x)
  · exact congrFun (datum_eq_finiteDatum f ψ κ) _
  rw [SignedHierarchyData.finiteDatum_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hn : k≤N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  apply Finset.sum_congr rfl
  intro i _
  rw [tag_eq_pullback f ψ κ k hn i t x]
  ring

/-- The actual factory tag outputs identify these SAME original maps as
canonical flows. No incoming partition data are needed for at_time. -/
theorem canonical_flow {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (hQ : QuietHierarchyEulerParameterFamily.TagData f.quiet)
    (hT : TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered)
    (ψ : ℝ) (κ : Branch) :
    Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (f.vorticities ψ (branchMode κ) t))
      (evolution f ψ κ).flow (evolution f ψ κ).inverseFlow := by
  cases κ with
  | quiet => simpa [evolution,branchMode,FiniteFamily.vorticities] using (hQ f.p).1
  | trig => simpa [evolution,branchMode,FiniteFamily.vorticities] using (hT ψ).1

/-- The coarsest tags of both branches start from the SAME disk within
this cutoff. The centers may vary with the cutoff. -/
theorem coarsest_transport {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (hN : 0<N) (κ : Branch) (i : Fin 4) :
    Flow.ExactTransport (f.tags ψ (branchMode κ) 0 i)
      (TranslatedDiskLp.density (a s.q s.L 0) (paddedCenters f ψ .quiet 0 i)) (evolution f ψ κ).flow := by
  have h:=tag_transport f ψ κ 0 (Nat.zero_le N) i
  have hc:paddedCenters f ψ κ 0 i=paddedCenters f ψ .quiet 0 i:=by
    cases κ with
    | quiet => rfl
    | trig => exact congrFun (coarsest_centers_eq f ψ hN) i
  rw [hc] at h
  exact h

def level {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (k : ℕ) (t : ℝ) : Plane→ℝ :=
  LocalizedSignedPatchTest.core (Gamma s.q s.L k) ConfigurationField.strength
    (fun i=>f.tags ψ (branchMode κ) k i t)

/-- Separate the actual index-zero core from the actual higher levels. -/
theorem observable_partition {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (evolution f ψ κ).vorticity t=ᵐ[volume] (fun x=>
      LocalizedSignedPatchTest.core (Gamma s.q s.L 0) ConfigurationField.strength
        (fun i=>f.tags ψ (branchMode κ) 0 i t) x+
      ∑ k∈Finset.range (N+1),if k=0 then 0 else level f ψ κ k t x) := by
  have h:=at_time f ψ κ t ht
  rw [←evolution_vorticity] at h
  filter_upwards [h] with x hx
  rw [hx]
  have hLevel (k:ℕ):(∑i:Fin 4,(Gamma s.q s.L k*ConfigurationField.strength i)*
      f.tags ψ (branchMode κ) k i t x)=level f ψ κ k t x:=by
    unfold level LocalizedSignedPatchTest.core
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hLevel]
  change (∑k∈Finset.range (N+1),level f ψ κ k t x)=level f ψ κ 0 t x+_
  calc
    _ = ∑k∈Finset.range (N+1),((if k=0 then level f ψ κ 0 t x else 0)+
        (if k=0 then 0 else level f ψ κ k t x)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk:k=0 <;> simp [hk]
    _ = _ := by rw [Finset.sum_add_distrib];simp

theorem level_zero_outside {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀)
    (ψ : ℝ) (κ : Branch) (k : ℕ) (t : ℝ) (S : Set Plane)
    (h:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),x∉S→f.tags ψ (branchMode κ) k i t x=0) :
    ∀ᵐx∂(volume:Measure Plane),x∉S→level f ψ κ k t x=0 := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hout
  unfold level LocalizedSignedPatchTest.core
  apply Finset.sum_eq_zero
  intro i _
  change ConfigurationField.strength i*Gamma s.q s.L k*f.tags ψ (branchMode κ) k i t x=0
  rw [hx i hout,mul_zero]

end EulerLean.Patch.OriginalFiniteFamilyPartition
