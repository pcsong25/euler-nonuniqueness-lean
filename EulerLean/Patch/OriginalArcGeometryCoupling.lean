import EulerLean.Patch.OriginalActivatedGeometryContinuation
import EulerLean.Patch.OriginalDormantReceiverContinuation

/-! On a full compact arc, the coarser dormant levels and the active
donors are stopped at the same physical time. Combining the two
continuations avoids assuming either set of bounds past a first failure. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalArcGeometryCoupling
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport MaterialCombinedGeometricStop MaterialGeometricFirstExit
open OriginalMaterialDonorQuery OriginalActivatedGeometryContinuation OriginalStageSeparation
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem eventually_continue {q B δ rn ap c C Cfr hStar sEnt Csched : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hc : c≤ap/4) (hC : 1≤C)
    (hh : 0<hStar) (he : 0<sEnt) (hCs : 0≤Csched) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η T a : ℝ} {N : ℕ} {hq₀ : 1<q},∀ degrees : Finset ℕ,
    QuietNumericalData q L B ε δ rn η (2*C) degrees → ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c C Cfr hStar sEnt N p u eQ eT →
    ∀ (ψ:ℝ) (k:ℕ),k<N → 0<T → 0≤a → a≤T → T≤1 → T≤Csched*(∑ j∈Finset.Icc (k+1) N,tau q L j*(1+ell q L j)) →
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let W := region q L δ rn C k (Ω 1) (μ 1) μ₀ Weak
    let I := region q L δ rn C k (Ω 1) (μ 1) μ₀ Strict
    let U := Higher (·≤·) q L ap k N (μ 1) core
    let V := Higher (·<·) q L ap k N (μ 1) core
    (∀ t∈Icc (0:ℝ) a,U t) → V a →
    (∀ H∈Ioc a T,(∀ t∈Icc (0:ℝ) H,W t) → (∀ t∈Icc (0:ℝ) H,U t) →
      (∀ t∈Icc (0:ℝ) H,∀ j≤N,ρ j t≤δ*R L j) → V H) →
    (∀ t∈Icc (0:ℝ) T,W t) ∧ (∀ t∈Icc (0:ℝ) T,I t) ∧
      (∀ t∈Icc (0:ℝ) T,U t) ∧ (∀ t∈Icc a T,V t) ∧
      (∀ t∈Icc (0:ℝ) T,∀ j≤N,ρ j t<δ*R L j/2) ∧
      ∀ j : Fin (N+1),(j:ℕ)≤k → CurrentConcentrationData q L δ rn c C Cfr hStar sEnt 0 (T/tau q L j) j Ω μ ∧
        ∀ t∈Icc (0:ℝ) T,|physicalDifference q L j μ t|≤hStar/2 := by
  filter_upwards [OriginalActivatedGeometryContinuation.eventually_continue (B:=B) hq hδ hδ₁ hrn hr hap hap₁ (u 0),
    OriginalDormantReceiverContinuation.eventually_continue (B:=B) (Cfr:=Cfr) hq hδ hδ₁ hrn hr hap hap₁ hc hC hh he hCs u] with L hOuter hDormant
  intro ε η T a N hq₀ degrees hNum p eQ eT hQ hTag hMatch hConc ψ k hk hT ha haT hT₁ hSchedule
  dsimp only
  intro hPast hEntry hTest
  let Ω := (eT ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
  let U := Higher (·≤·) q L ap k N μ core
  let W := region q L δ rn C k Ω μ μ₀ Weak
  have hActive (H:ℝ) (haH:a≤H) (hHT:H≤T) (hW:∀t∈Icc (0:ℝ) H,W t) :=
    hOuter hNum.2.2.2.2.2.2.2.2.2.1 p hTag ψ C a H ha haH (hHT.trans hT₁) hW hPast hEntry
      (fun b hb=>hTest b ⟨hb.1,hb.2.trans hHT⟩ (fun t ht=>hW t ⟨ht.1,ht.2.trans hb.2⟩))
  have hD := hDormant degrees hNum p eQ eT hQ hTag hMatch hConc ψ k hk hT hT₁ hSchedule (by
    intro H hH hW _ t ht j hj hkj
    have hU : U t := by
      by_cases h:a≤H
      · exact (hActive H h hH.2 hW).1 t ht
      · exact hPast t ⟨ht.1,ht.2.trans (le_of_not_ge h)⟩
    exact Or.inr ⟨(hU j hj hkj).2,(hU j hj hkj).1⟩)
  have hA := hActive T haT le_rfl hD.1
  exact ⟨hD.1,hD.2.1,hA.1,hA.2.1,hA.2.2,hD.2.2.2⟩

end EulerLean.Patch.OriginalArcGeometryCoupling
