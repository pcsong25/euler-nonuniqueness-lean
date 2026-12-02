import EulerLean.Patch.OriginalCrossingRightExtension
import EulerLean.Patch.OriginalMaterialMacroContinuation

/-! A section time is measured from the original zero throughout the
induction. Its continuity under a continuous original parameter follows
from the strict stopped geometry and the measured positive crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalSectionTimeContinuity
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open MaterialCombinedGeometricStop MaterialGeometricFirstExit OriginalMaterialDonorQuery OriginalStageSeparation
open QuietHierarchyEulerParameterFamily (Parameters)
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped Topology

/-- First physical time in the closed unit interval at the signed level. -/
def firstTime (D : ℝ→ℝ) (h : ℝ) : ℝ := sInf {t∈Icc (0:ℝ) 1|D t=h}

theorem firstTime_eq {D : ℝ→ℝ} {h t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hD : D t=h)
    (hBefore : ∀ s∈Ico (0:ℝ) t,D s<h) : firstTime D h=t := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ht,hD⟩,?_⟩
  intro s hs
  exact le_of_not_gt (fun hst=>(hBefore s ⟨hs.1.1,hst⟩).ne hs.2)

private theorem continuous_time {X : Type*} [TopologicalSpace X] {D : X→ℝ→ℝ} {h:ℝ}
    (hc : Continuous (fun z:X×Icc (0:ℝ) 1=>D z.1 z.2))
    (rows : ∀ x,∃ T∈Ioo (0:ℝ) 1,D x T=h ∧ (∀ t∈Ico (0:ℝ) T,D x t<h) ∧ ∀ᶠ z in 𝓝[>] T,h<D x z) :
    Continuous (fun x=>firstTime (D x) h) := by
  let hit := fun x=>firstTime (D x) h
  have hr (x:X) : hit x∈Ioo (0:ℝ) 1 ∧ D x (hit x)=h ∧ (∀t∈Ico (0:ℝ) (hit x),D x t<h) ∧ ∀ᶠz in 𝓝[>] (hit x),h<D x z := by
    obtain ⟨T,hT,hD,hBefore,he⟩ := rows x
    have hEq : hit x=T := firstTime_eq (D:=D x) (Ioo_subset_Icc_self hT) hD hBefore
    rw [hEq]
    exact ⟨hT,hD,hBefore,he⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  exact OriginalPositiveCrossingContinuity.continuousAt_first_hit (f:=D) (hit:=hit) hc
    (fun y=>⟨(hr y).1,(hr y).2.1,(hr y).2.2.1⟩) x (hr x).2.2.2

/-- Tested mixed geometry improves the enclosing radii, so the strict
lower chart at the measured time has a right neighborhood. The physical
derivative and positive escape follow on that extended chart. -/
theorem eventually_at_section {q B δ rn ap C hStar : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hC : 1≤C) (hh : 0<hStar) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η T : ℝ} {N : ℕ} {hq₀ : 1<q},∀ degrees : Finset ℕ,
    QuietNumericalData q L B ε δ rn η (2*C) degrees → ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ (ψ : ℝ) (n : Fin (N+1)),(n:ℕ)<N → T∈Ioo (0:ℝ) 1 →
    let Ω := (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let D := physicalDifference q L n μ
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))) (centers (μ 1 j))
    D T=hStar → (∀ t∈Icc (0:ℝ) T,region q L δ rn C n Ω (μ 1) μ₀ Weak t) →
    region q L δ rn C n Ω (μ 1) μ₀ Strict T →
    (∀ t∈Icc (0:ℝ) T,∀ j≤N,(n:ℕ)<j → StageBounds q L rn ap j (μ 1 j) (core j t) t) →
    ∃ v : ℝ,HasDerivAt D v T ∧ (lambda/4*hStar)/tau q L n≤v ∧ 0<v ∧ ∀ᶠ z in 𝓝[>] T,hStar<D z := by
  filter_upwards [OriginalCrossingRightExtension.eventually_escape (B:=B) hq hδ hδ₁ hrn
    (by linarith only [hr,hap₁]) hC hh,
    OriginalMaterialMacroContinuation.eventually_continue (B:=B) hq hδ hδ₁ hrn hr hap hap₁ (u 0)] with L hRight hConf
  intro ε η T N hq₀ degrees hN p eQ eT hQ hTag hMatch ψ n hn hT
  dsimp only
  intro hDT hW hI hUpper
  have hHalf := (hConf hN.2.2.2.2.2.2.2.2.2.1 (N:=N) (hq₀:=hq₀) p hTag ψ T hT.1.le hT.2.le (by
      intro H hH _ t ht j hj
      have htT : t∈Icc (0:ℝ) T := ⟨ht.1,ht.2.trans hH.2⟩
      by_cases hjn:j≤(n:ℕ)
      · have hw := hW t htT ⟨j,Nat.lt_succ_of_le hjn⟩
        exact Or.inl ⟨hw.2.2.2,hw.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
      · exact hUpper t htT j hj (lt_of_not_ge hjn))).1
  exact hRight (T:=T) (N:=N) (hq₀:=hq₀) hT degrees hN p u eQ eT hQ hTag hMatch ψ n hn hDT hW hI
      (fun t ht j hj=>(hHalf t ht j hj).le.trans (half_le_self (mul_nonneg hδ.le (R_pos L j).le)))
      (fun j hj=>(hHalf T ⟨hT.1.le,le_rfl⟩ j hj).trans (half_lt_self (mul_pos hδ (R_pos L j))))

/-- This uses the actual positive face only at the measured section.
Strict earlier values include the prehistory before the receiver's own
entry. Every higher level may be in a different separated stage. -/
theorem eventually_continuous {X : Type*} [TopologicalSpace X] {q B δ rn ap C hStar : ℝ}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hC : 1≤C) (hh : 0<hStar) (u : ℝ→VortexState) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η : ℝ} {N : ℕ} {hq₀ : 1<q},∀ degrees : Finset ℕ,
    QuietNumericalData q L B ε δ rn η (2*C) degrees → ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ (angle : X→ℝ),Continuous angle → ∀ n : Fin (N+1),(n:ℕ)<N →
    let Ω := fun x=>(eT (angle x)).vorticity
    let μ := fun (x:X) (b:Fin 2)=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (angle x)
    let μ₀ := fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (angle x)
    let D := fun x=>physicalDifference q L n (μ x)
    let core := fun x j=>SourceSupportRadiusContinuity.rawRadius (μ₀ x j)
      (IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω x t))) (centers (μ x 1 j))
    (∀ x,∃ T∈Ioo (0:ℝ) 1,D x T=hStar ∧ (∀ t∈Ico (0:ℝ) T,D x t<hStar) ∧
      (∀ t∈Icc (0:ℝ) T,region q L δ rn C n (Ω x) (μ x 1) (μ₀ x) Weak t) ∧
      region q L δ rn C n (Ω x) (μ x 1) (μ₀ x) Strict T ∧
      (∀ t∈Icc (0:ℝ) T,∀ j≤N,(n:ℕ)<j → StageBounds q L rn ap j (μ x 1 j) (core x j t) t)) →
    Continuous (fun x=>firstTime (D x) hStar) ∧ ∀ x,
      let T := firstTime (D x) hStar
      T∈Ioo (0:ℝ) 1 ∧ D x T=hStar ∧ (∀ t∈Ico (0:ℝ) T,D x t<hStar) ∧
        ∃ v : ℝ,HasDerivAt (D x) v T ∧ (lambda/4*hStar)/tau q L n≤v ∧ 0<v ∧
          ∀ᶠ z in 𝓝[>] T,hStar<D x z := by
  filter_upwards [eventually_at_section (B:=B) hq hδ hδ₁ hrn hr hap hap₁ hC hh u] with L hFaces
  intro ε η N hq₀ degrees hN p eQ eT hQ hTag hMatch angle ha n hn
  dsimp only
  intro hInput
  let μ := fun (x:X) (b:Fin 2)=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (angle x)
  let D := fun x=>physicalDifference q L n (μ x)
  let hit := fun x=>firstTime (D x) hStar
  have hEach (x:X) : hit x∈Ioo (0:ℝ) 1 ∧ D x (hit x)=hStar ∧ (∀t∈Ico (0:ℝ) (hit x),D x t<hStar) ∧
      ∃ v:ℝ,HasDerivAt (D x) v (hit x) ∧ (lambda/4*hStar)/tau q L n≤v ∧ 0<v ∧ ∀ᶠz in 𝓝[>] (hit x),hStar<D x z := by
    obtain ⟨T,hT,hDT,hBefore,hW,hI,hUpper⟩ := hInput x
    have htEq : hit x=T := firstTime_eq (D:=D x) (h:=hStar) (Ioo_subset_Icc_self hT) hDT hBefore
    rw [htEq]
    exact ⟨hT,hDT,hBefore,hFaces degrees hN p eQ eT hQ hTag hMatch (angle x) n hn hT hDT hW hI hUpper⟩
  let par : X×Icc (0:ℝ) 1 → ℝ×Icc (0:ℝ) 1 := fun z=>(angle z.1,z.2)
  have hPar : Continuous par := (ha.comp (show Continuous (fun z:X×Icc (0:ℝ) 1=>z.1) from continuous_fst)).prodMk continuous_snd
  have hJoint := OriginalPositiveCrossingContinuity.joint_original_difference hq p u eQ eT hQ hTag n
  have hCont := hJoint.comp hPar
  refine ⟨continuous_time (D:=D) hCont (fun x=>?_),hEach⟩
  obtain ⟨ht,hd,hb,v,_,_,_,hes⟩ := hEach x
  exact ⟨hit x,ht,hd,hb,hes⟩

end EulerLean.Patch.OriginalSectionTimeContinuity
