import EulerLean.Patch.PhysicalNeutralGradientTails
import EulerLean.Scales.TriggeredOutgoingInitialParameters

/-! Printed pp. 40–45, 68–69. At every sufficiently late scale, on the
given outgoing orbit, each actual finite triggered family has a positive
initial prefix with its true deeper gradient in receiver units. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ChosenScaleDeepPrefix
open Set MeasureTheory Euler Vortex ConfigurationField Scales
open QuietHierarchyEulerParameterFamily (Parameters)
open TriggeredHierarchyInitialNeutralEnvelopesC1 PhysicalNeutralGradientTails
open scoped ENNReal Topology

def Prefix (q L K δ : ℝ) (N : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ) : Prop :=
  ∃ S₀ > 0, S₀ ≤ 1 ∧ InitialEnvelopes q L K N μ S₀ ∧
  ∃ S > 0, S ≤ S₀ ∧ ∀ t ∈ Icc (0:ℝ) S, ∀ n : ℕ,
    ∀ x ∈ Metric.closedBall (TransportedCanonicalReference.reference 1 Ω t+(R L n:Plane)) (2*δ*R L n),
      DeepEstimate q L (256*Real.exp 64*(14*K+64)) (14*K+64) t N n μ x

theorem exists_threshold {q rn ap δ : ℝ} (hq : 3 ≤ q)
    (hrn : 0 < rn) (hap : 0 < ap) (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (B Kmin : ℝ) :
    ∃ K₀ ≥ max 16 Kmin, ∀ K ≥ K₀, ∀ a < 0, ∀ (u : ℝ → VortexState) (C₀ : ℝ),
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u →
      ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, ∀ L ≥ L₀, ∀ {N : ℕ} {hq₁ : 1 < q},
      ∀ p : Parameters q L B N,
      ∀ {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → ∀ ψ : ℝ,
        Prefix q L K δ N (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) (e ψ).vorticity := by
  obtain ⟨Rp,_,_,_,δp,hδp,_,ηp,hηp,_,_,Cp,_,hInit⟩ :=
    TriggeredHierarchyInitialNeutralEnvelopesC1.exists_constants hrn hap hapmax hrnmax
  obtain ⟨K₀,hK₀,hChoose⟩ := TriggeredOutgoingInitialParameters.exists_threshold
    hq hap (half_pos hap) hδp hδ hηp hrn B Kmin
  refine ⟨K₀,hK₀,?_⟩
  intro K hK a ha u C₀ hSource Lbase
  obtain ⟨Cs,hCs,hStart⟩ := hInit K ((le_max_left _ _).trans (hK₀.trans hK))
  obtain ⟨L₀,hL₀,_,hLater⟩ := hChoose K hK (u 0) Cs hCs Lbase
  refine ⟨L₀,hL₀,?_⟩
  intro L hLate N hq₁ p e he ψ
  obtain ⟨hL,hScale,hBox,hη,hMargin,hSmall,hCost,hGrowth⟩ := hLater L hLate
  obtain ⟨hOrbit,hA,hV,hU,hC,hR,hDir,_,_⟩ := hSource
  obtain ⟨T,_,hT1,_,_,_,_,_,S₀,hS₀,hS₀T,hEnv⟩ :=
    hStart hq hL hScale hδ hδmax hSmall hBox (fun j _ => (hη j).2.1) hCost.le
      (hGrowth N) ha u hOrbit hA hV hU hC hR hDir p hMargin he ψ
  obtain ⟨M,_,_,hTM,_,_,hMacro⟩ := TriggeredHierarchyCommonMacroPrefixC1.common_prefix
    p (u 0) hq (L_pos_of_log_eight_le hL).le hδ hBox hMargin he
  let TM := QuietHierarchyInitialCarrier.prefixTime q L δ M N
  let S := min S₀ TM
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let Ω := (e ψ).vorticity
  have hS₀1 := hS₀T.trans hT1
  refine ⟨S₀,hS₀,hS₀1,hEnv,S,lt_min hS₀ hTM,min_le_left _ _,?_⟩
  obtain ⟨hflow,_,_,_,_,htr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  obtain ⟨hCB,hCI,hB,hI⟩ := hEnv
  intro t ht n x hx
  have ht₀ : t ∈ Icc (0:ℝ) S₀ := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have htM : t ∈ Icc (0:ℝ) TM := ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  let Z := TransportedCanonicalReference.reference 1 Ω t
  have hCarrier (j : ℕ) (hj : j ≤ N) (i : Fin 4) : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(R L j:Plane)) (δ*R L j) → μ j i t y = 0 := by
    have hCar : ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (Z+(R L j:Plane)) (3*δ*R L j/4) → μ j i t y = 0 := by
      simpa only [μ,Z,Ω,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hj] using
        (hMacro ψ t htM ⟨j,Nat.lt_succ_of_le hj⟩ i).1
    have hRad : 3*δ*R L j/4 ≤ δ*R L j := by nlinarith only [mul_nonneg hδ.le (R_pos L j).le]
    exact hCar.mono fun y hy hout => hy fun hin => hout (Metric.closedBall_subset_closedBall hRad hin)
  apply deep hq hL hδ.le hδmax hCI hCB hflow μ
    (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ) (fun j _ i => htr j i)
    (fun j hj i => (hTags j hj i).1) (fun j hj i => (hTags j hj i).2.1)
    (fun j hj i => (hTags j hj i).2.2.1) (fun j hj i => (hTags j hj i).2.2.2.1)
    ⟨ht.1,ht₀.2.trans hS₀1⟩ Z x hCarrier hx
  · intro j hj
    exact (hI j ((by omega : 1 ≤ n+2).trans (Finset.mem_Ico.mp hj).1)
      (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2.2 t ht₀
  · intro j hj
    exact (hB t ht₀ j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).2.2

end EulerLean.Patch.ChosenScaleDeepPrefix
