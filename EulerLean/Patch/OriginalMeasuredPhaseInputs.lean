import EulerLean.Patch.OriginalDescendingArcFamily
import EulerLean.Scales.SourceComparisonShortClock

/-! The physical phase laws use a short entry clock, the original moving
line between adjacent means, and a fixed compact-arc error threshold.
All three are available on the measured material interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMeasuredPhaseInputs
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDescendingReceiverEntry OriginalOrdinaryArcStages OriginalFirstCompactArc
open OriginalMaterialDonorQuery OriginalReceiverSectionSchedule StoppedWeightedReceiverCrossing
open ReceiverShootingPhaseInterval SourceNormalizationJetsC1 OriginalActivatedGeometryContinuation
open SelectedCurrentAdjacentLineHelper HierarchyQuietSelectedInitialMeanC1 HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

/-- A smaller admitted original arc error satisfies every larger tolerance,
with the same section, outgoing state, and material impulse. -/
theorem full_mono {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
    Rp Cp Cg small large T ta θ : ℝ} {N k : ℕ} {uRef u : ℝ→VortexState} {Q : Circle}
    {Ω : ℝ→Plane→ℝ} {μ : ℕ→Fin 4→ℝ→Plane→ℝ} (hle : small≤large)
    (h : FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap Rp Cp Cg
      small T ta θ uRef u Q N k Ω μ) :
    FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap Rp Cp Cg
      large T ta θ uRef u Q N k Ω μ := by
  obtain ⟨hCon,hTube,s,hs,hr,hD,hU,hT,hState,hE,hRest⟩ := h
  exact ⟨hCon,hTube,s,hs,hr,hD,hU,hT,hState,hE.trans hle,hRest⟩

theorem arc_mono {q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K
    Rp Cp Cg small large ta : ℝ} {N k : ℕ} {uRef u : ℝ→VortexState} {Q : Circle}
    {Ω : Fin 2→ℝ→Plane→ℝ} {μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ} {μ₀ : ℕ→Fin 4→Plane→ℝ}
    (hle : small≤large) (h : ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar Cgeometry
      CArc Ctime Cstate K Rp Cp Cg small ta N k Ω μ μ₀ uRef u Q) :
    ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K
      Rp Cp Cg large ta N k Ω μ μ₀ uRef u Q := by
  obtain ⟨hW,hI,hU,hS,hM,hLower,Φ,hΦ,hIn,hFull⟩ := h
  exact ⟨hW,hI,hU,hS,hM,hLower,Φ,hΦ,hIn,full_mono hle hFull⟩

theorem eventually_clock {q hStar Tplus : ℝ} (hq : 3≤q) (ent : Fin 2→ℝ)
    (he₀ : 0≤ent 0) (hT : 0≤Tplus) :
    let Cs := coefficient lambda cw hStar Tplus ent
    ∀ᶠ L : ℝ in atTop,∀ n N : ℕ,∀ te : ℝ,0≤te → te≤Cs*OriginalSectionSchedule.duration q L (n+1) N →
    te/tau q L n<1 ∧ ∀ i : Fin 2,
      let V := schedule lambda (ent i) cw hStar*(1+ell q L n)
      te/tau q L n+V≤(1+Cs)*(1+ell q L n) ∧
      ∀ v≤V,∀ s≤Tplus,time (time te (tau q L n) v) (tau q L n) s/tau q L n≤(1+Cs)*(1+ell q L n) := by
  let Cs := coefficient lambda cw hStar Tplus ent
  have hCs : 0≤Cs := coefficient_nonneg he₀ hT
  filter_upwards [SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one] with L hShort
  intro n N te hte hPast
  have hEarly := hShort.2.2 n (n+1) N (Nat.lt_succ_self _) te hte
    (hPast.trans (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hq hShort.1 (n+1) N) hCs))
  refine ⟨hEarly,?_⟩
  intro i
  have hE := ell_nonneg hq hShort.1 n
  have he : 0≤1+ell q L n := by linarith only [hE]
  have hCoeff : schedule lambda (ent i) cw hStar+Tplus≤Cs := by
    apply add_le_add_left
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA := mul_le_mul_of_nonneg_right hCoeff he
  have hArc := mul_nonneg hT hE
  refine ⟨by nlinarith only [hEarly,hE,hA,hArc,hT],?_⟩
  intro v hv s hs
  have ht : time (time te (tau q L n) v) (tau q L n) s/tau q L n=te/tau q L n+v+s := by
    unfold time
    field_simp [(tau_pos q L n).ne']
  rw [ht]
  nlinarith only [hEarly,hE,hA,hArc,hv,hs]

/-- The real adjacent-centroid line at the already measured outgoing
section, using the simultaneous weak geometry up to that section. -/
theorem at_entry {q L B δ rn ap C hStar ε η te : ℝ} {N k : ℕ} {hq₀ : 1<q}
    (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64) (hrn : 0<rn) (hr : rn≤ap/64)
    (hap : 0<ap) (hap₁ : ap≤1/2) (hk : k<N) (hte : 0<te) (hte₁ : te≤1)
    (degrees : Finset ℕ) (hNum : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    (p : Parameters q L B N) (u : ℝ→VortexState)
    {eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT) (hMean : InitialMeanData q L B N p u eT)
    (ψ : ℝ) (ΩQ : ℝ→Plane→ℝ) (μQ : ℕ→Fin 4→ℝ→Plane→ℝ) :
    let Ω := fun b : Fin 2=>if b=0 then ΩQ else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then μQ else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    Entry q L δ rn ap C hStar te N k Ω μ μ₀ → CurrentAdjacentData q L δ ap te te 0 k N (Ω 1) (μ 1) := by
  dsimp only
  intro hEntry
  have hInit := hNum.2.2.2.2.2.2.2.2.2.2.1 0
  have hR : R L 0=1 := by simp [R]
  have hd : d q L 0=h L := by simp [d,hR]
  rw [hR,hd,mul_one] at hInit
  have hm : h L/4≤δ := by linarith only [hInit,(a_pos q L 0).le,(h_pos L).le,hδ.le]
  obtain ⟨hW,_,hHi,_,hM,_⟩ := hEntry
  have hLow (t:ℝ) (ht:t∈Icc (0:ℝ) te) (j:ℕ) (hj:j≤k) := hW t ht ⟨j,Nat.lt_succ_of_le hj⟩
  exact current_adjacent_line hq hNum.1 hNum.2.1 hδ hδ₁ hap hap₁ hrn hr hm p u hTag hMean ψ k hk te hte hte₁
    hM (fun t ht j hj=>(hLow t ht j hj).2.2.2) (fun t ht j hj=>(hLow t ht j hj).1.trans
      (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le))
    (fun t ht j hj hkj=>(hHi t ht j hj hkj).2) (fun t ht j hj hkj=>(hHi t ht j hj hkj).1)
    te 0 hte.le le_rfl (by rw [mul_zero,add_zero])

end EulerLean.Patch.OriginalMeasuredPhaseInputs
