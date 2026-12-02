import EulerLean.Patch.OriginalProposition67Global

/-!
# Choice of localization radius in Proposition 6.7

Any positive allowed internal macro radius can be fixed before the scale
and all cutoffs. In particular the final open macro ball can have radius
strictly below 1/64, the choice at the start of Section 4.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalProposition67ScaleChoice
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationFiniteShooting
open OriginalAmplificationTrace OriginalTimewiseCoreSupport OriginalFiniteFamilyData
open OriginalAmplificationMeasuredArc MaterialCombinedGeometricStop
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedAngularPatchC1 HierarchySourceCurrentWeightedDefectC1
open CanonicalSpatialRescaling
open SourceNormalizationJetsC1
open scoped ENNReal Topology

open OriginalProposition67 OriginalProposition67Global BoundedEulerGlobalFields

theorem at_radius {q δ : ℝ} (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (Lbase : ℝ) :
    ∃ b : Settings, CofinalOriginalAmplification.Choices q
      (max 1 HierarchySourceDefectBoundC1.shapeConstant) (1/64) (1/16) (1/512) (1/2) δ b ∧
    ∃ Ccore > 0, ∃ L ≥ Lbase, ∃ hq₀ : 1 < b.q,
      ∀ N : ℕ, 1 ≤ N → ∃ f : FiniteFamily (atScale b L) N hq₀, ∃ ψ T : ℝ,
        PhysicalData f ψ T b.B Ccore (2*δ) (1/2) := by
  have hg:OriginalDonorScaleChoice.Admissible q (1/512) (1/2) δ:=
    ⟨hq,by norm_num,by norm_num,by norm_num,by norm_num,hδ,hδmax⟩
  obtain ⟨b,hChoices,η,hη,Cb,hCb,Rt,hRt,Ct,hCt,Gt,hGt,arcTarget,hTarget,threshold,hThreshold,hq₀,hChoose⟩:=
    CofinalOriginalAmplification.exists_family hq le_rfl (by norm_num : (0:ℝ)<1/64) (by norm_num)
      (by norm_num : (0:ℝ)<1/16) (by norm_num) 1 zero_lt_one hδ hδmax
      (by norm_num : (0:ℝ)<1/512) (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num) ∅ Lbase
  have hKeep:=hChoices
  obtain ⟨hqeq,hCfr,hheq,hceq,hrneq,hapeq,hδeq,hC,hB,hEnt,hAdm,hK,hMode,a,ha,C₀,hC₀,hSource,hRef⟩:=hKeep
  have hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ:=by
    rw [hqeq,hrneq,hapeq,hδeq];exact hg
  have hh:0<b.hStar:=by rw [hheq];norm_num
  have hc:b.c≤1/4:=by rw [hceq];norm_num
  have he (i:Fin 2):0≤b.ent i:=(hMode i).2.2.1.le
  have hp:=hRef
  obtain ⟨_,_,hTa,_,hLong,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hp
  have hPlus:0≤b.P.Tplus:=(hTa.trans hLong).le
  obtain ⟨L₀,hLater⟩:=eventually_atTop.1 (eventually_on_selected b hGeom hC hh he hPlus hc hB)
  obtain ⟨L,hL,hNum,hGeneric,hSch,hAt⟩:=hChoose L₀
  have hL0:L₀≤L:=(le_max_right _ _).trans hL
  have hPos:0<coreConstant b Ct:=by
    unfold coreConstant
    have hm:0<max Ct (max b.C (max b.P.CArc b.P.Cpair))*(2:ℝ)^(2/5:ℝ):=
      mul_pos (zero_lt_one.trans_le (hCt.trans (le_max_left Ct _))) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2/5:ℝ))
    linarith only [hm]
  refine ⟨b,hChoices,coreConstant b Ct,hPos,L,(le_max_left _ _).trans hL,hq₀,?_⟩
  intro N hN
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  obtain ⟨f,hData,hEvolution,φ,x,hInitial,hSelected⟩:=hAt r
  have h:=hLater L hL0 ∅ hNum hGeneric f hCt hData hEvolution φ x hSelected (hSch 0 (r+1))
  refine ⟨f,x-φ 0-Real.pi/4,positiveTime f (fun y=>y-φ 0-Real.pi/4) 0 x,?_⟩
  simpa only [atScale,coreConstant,hδeq] using h
/-- Both global bounded solutions, with all finite amplification conclusions
and an open localization ball of radius R_n/128. -/
theorem exists_global_family {q : ℝ} (hq : 3 ≤ q) (Lbase : ℝ) :
    ∃ b : Settings, CofinalOriginalAmplification.Choices q
      (max 1 HierarchySourceDefectBoundC1.shapeConstant) (1/64) (1/16) (1/512) (1/2) (1/256) b ∧
    ∃ Ccore > 0, ∃ L ≥ Lbase, ∃ hq₀ : 1 < b.q,
      ∀ N : ℕ, 1 ≤ N → ∃ f : FiniteFamily (atScale b L) N hq₀, ∃ ψ T : ℝ,
        PhysicalData f ψ T b.B Ccore (1/128) (1/2) ∧
        ∃ G : Compactness.Branch → ℝ → Slice, ∀ κ, GlobalData f ψ κ (G κ) := by
  obtain ⟨b, hb, Ccore, hC, L, hL, hq₀, h⟩ :=
    at_radius hq (by norm_num : (0:ℝ) < 1/256) (by norm_num) Lbase
  refine ⟨b, hb, Ccore, hC, L, hL, hq₀, ?_⟩
  intro N hN
  obtain ⟨f, ψ, T, hf⟩ := h N hN
  have hg := extend_branch f ψ
  exact ⟨f, ψ, T, by simpa only [show (2:ℝ)*(1/256)=1/128 by norm_num] using hf,
    fun κ => (hg κ).choose, fun κ => (hg κ).choose_spec⟩

end EulerLean.Patch.OriginalProposition67ScaleChoice
