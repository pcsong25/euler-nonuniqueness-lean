import EulerLean.Patch.OriginalOrdinaryArcPrefixes
import EulerLean.Patch.OriginalOrdinaryArcStages

/-! The SAME already chosen ordinary factory, with true original-entry
and arbitrary-prefix capabilities on one common all-later scale. No source,
reference, section, K or physical phase is selected again. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalOrdinaryArcApplication
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

/-- Keep the entire given501 factory FIRST, then append the genuine
original-entry/prefix supplier and the uniform measured-entry margin.
Its long arc and auxiliary arc constants stay explicitly distinct. -/
theorem exists_threshold
    {q B δ rn ap C c Cfr hStar sEnt Tplus εref Ta b δarc cFull CgeometryFull CArcFull Ctime Cstate
      Rpair Cpair Cgrowth K : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hrn : 0 < rn) (hrnmax : rn ≤ ap/64) (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (hC : 1 ≤ C) (hTplus : 0 ≤ Tplus) (hδarc : 0 < δarc) (hCArcFull : 1 ≤ CArcFull)
    (hεref : 0 < εref) (hStarPos : 0 < hStar) (hStarMax : hStar ≤ 1/16)
    (uOut uRef : ℝ → VortexState) (qSection : Circle)
    (hRef : FixedPositiveReferenceArcHelper.IncomingReferenceData hStar εref uRef)
    (hFull : ∀ target > 0, ∃ threshold > 0, ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, 0 ≤ L₀ ∧
      ∀ L ≥ L₀, Scales.ScaleMarginsAt q L ∧
        (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ 136*Scales.h L^Scales.beta q < δ ∧
          (∀ n : ℕ,3*(Scales.d q L n*rn) ≤ δ*Scales.R L n)) ∧
        ∀ (N : ℕ) {hq₀ : 1 < q} (p : Parameters q L B N)
          (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)),
        TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT → ∀ ψ : ℝ,
          OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cFull CgeometryFull CArcFull Ctime Cstate
            C K hStar δ rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (eT ψ).vorticity
            (TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ)) :
    ∃ cAux > 0,cAux ≤ 1/8 ∧ ∃ CgeometryAux ≥ 4,∃ CArcAux ≥ 1,
    ∀ target > 0,∃ threshold > 0,∀ Lrequest : ℝ,∃ L₀ ≥ Lrequest,0 ≤ L₀ ∧
    ∀ L ≥ L₀,Scales.ScaleMarginsAt q L ∧
      (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ 136*Scales.h L^Scales.beta q < δ ∧
        (∀ n : ℕ,3*(Scales.d q L n*rn) ≤ δ*Scales.R L n)) ∧
      (∀ n : ℕ,∀ t ∈ Icc (0:ℝ) 1,SelectedTriggeredLevelErrorSmallHelper.stateError q L B
        (HierarchySourceActionIntegralC1.actionConstant (2*C))
        (HierarchySourceStableBoundC1.stableConstant (2*C))
        (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t ≤ threshold) ∧
    ∀ {ε η : ℝ} (degrees : Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ {N : ℕ} {hq₀ : 1 < q}
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀
        (QuietHierarchyEulerParameterFamily.initial q L B p))
      (p : Parameters q L B N)
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀
        (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) eT →
    LowerMatchingData q L B N p uOut eQ eT →
      (∀ ψ : ℝ,OriginalOrdinaryArcOutgoing.OrdinaryStages q L Tplus Ta b δarc cFull CgeometryFull CArcFull Ctime Cstate
        C K hStar δ rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (eT ψ).vorticity
        (TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) eT ψ)) ∧
      OriginalOrdinaryArcPrefixes.OnFamily q L B δ rn ap C c Cfr hStar sEnt Tplus (min δarc (1/8))
        cAux CgeometryAux CArcAux (max CArcFull CArcAux) uOut uRef N eQ p eT := by
  obtain ⟨cAux,hcAux,hcMax,CgeometryAux,hCg,CArcAux,hCa,hPrefix⟩ :=
    OriginalOrdinaryArcPrefixes.exists_threshold hq hδ hδmax hrn hrnmax hap hapmax hC hTplus
      (lt_min hδarc (by norm_num)) (min_le_right _ _) (zero_le_one.trans hCArcFull)
      hεref hStarPos hStarMax uOut uRef hRef
  refine ⟨cAux,hcAux,hcMax,CgeometryAux,hCg,CArcAux,hCa,?_⟩
  intro target hTarget
  obtain ⟨threshold,hThreshold,hFactory⟩ := hFull target hTarget
  obtain ⟨Lstate,hState⟩ := eventually_atTop.mp
    (OriginalOrdinaryArcStages.eventually_entry_small hq hThreshold B C)
  refine ⟨threshold,hThreshold,?_⟩
  intro Lrequest
  obtain ⟨Lfull,hLfull,hLfull0,hF⟩ := hFactory Lrequest
  obtain ⟨L₀,hL₀,hL₀0,hP⟩ := hPrefix (max Lfull Lstate)
  have hFull₀ : Lfull ≤ L₀ := (le_max_left _ _).trans hL₀
  have hState₀ : Lstate ≤ L₀ := (le_max_right _ _).trans hL₀
  refine ⟨L₀,hLfull.trans hFull₀,hL₀0,?_⟩
  intro L hL
  obtain ⟨hScale,hNumbers,hGiven⟩ := hF L (hFull₀.trans hL)
  refine ⟨hScale,hNumbers,hState L (hState₀.trans hL),?_⟩
  intro ε η degrees hNum N hq₀ eQ p eT hQuiet hTag hLower
  exact ⟨hGiven N p eT hTag,(hP L hL).2 degrees hNum eQ p eT hQuiet hTag hLower⟩

end EulerLean.Patch.OriginalOrdinaryArcApplication
