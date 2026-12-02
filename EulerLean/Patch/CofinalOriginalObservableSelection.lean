import EulerLean.Patch.CofinalOriginalAmplification
import EulerLean.Patch.OriginalFiniteObservableRows

/-! The observable's geometric constant is supplied before the one
scale and the whole sequence of original finite Euler evolutions.
The initial angle, both physical times and all densities refer to the
same retained shot at each cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalOriginalObservableSelection
open Set Filter Euler Vortex Scales CorrectedEnergyStatic
open OriginalAmplificationState OriginalAmplificationAdvance OriginalAmplificationFiniteShooting
open HierarchyQuietSelectedTriggeredInitializationC1 OriginalFiniteObservableRows
open OriginalAmplificationTrace OriginalAmplificationMeasuredArc
open scoped Topology

theorem exists_family {q:ℝ} (hq:3≤q) (Cgap:ℝ) (hgap:0<Cgap) :
    ∃s:Settings,s.q=q ∧ 0<s.L ∧ 0<s.hStar ∧ OriginalDonorScaleChoice.Admissible s.q s.rn s.ap s.δ ∧
    (∃η:ℝ,QuietNumericalData s.q s.L s.B 1 s.δ s.rn η (2*s.C) ∅) ∧
    ∃hq₀:1<s.q,∃f:∀r:ℕ,FiniteFamily s (r+1) hq₀,∃ψ T:ℕ→ℝ,
      ∀r,Geometry s.q s.L s.hStar Cgap (r+1) ((f r).tags (ψ r)) (T r) :=by
  classical
  obtain ⟨b,hChoices,η,_,Cb,_,Rt,_,Ct,_,Gt,_,arcTarget,_,threshold,_,hq₀,hSelect⟩:=
    CofinalOriginalAmplification.exists_family (q:=q) (Cfr:=max 1 HierarchySourceDefectBoundC1.shapeConstant)
      (hStar:=1/64) (c:=1/16) (rn:=1/512) (ap:=1/2) (δ:=1/128) hq le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ∅ 1
  obtain ⟨hqb,_,hh,hc,hrn,hap,hδ,hC,hB,_,_,_,hMode,a,_,C₀,_,_,hRef⟩:=hChoices
  have hGeom:OriginalDonorScaleChoice.Admissible b.q b.rn b.ap b.δ:=by
    rw [hqb,hrn,hap,hδ]
    exact ⟨hq,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  have hStar:0<b.hStar:=by rw [hh]; norm_num
  have hStar₁:b.hStar≤1/16:=by rw [hh]; norm_num
  have hQuarter:b.c≤1/4:=by rw [hc]; norm_num
  have hArc:0≤b.P.Tplus:=(hRef.2.2.1.trans hRef.2.2.2.2.1).le
  obtain ⟨L₀,hRows⟩:=eventually_atTop.1 (eventually_on_retained b hGeom hC hStar hStar₁
    (fun i=>(hMode i).2.2.1.le) hArc hQuarter hB.le Cgap hgap)
  obtain ⟨L,hL,hNum,hGeneric,hSch,hAt⟩:=hSelect L₀
  let s:=atScale b L
  have hOne:0<L:=zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hFor (r:ℕ):∃f:FiniteFamily s (r+1) hq₀,∃ψ T:ℝ,
      Geometry s.q L s.hStar Cgap (r+1) (f.tags ψ) T:=by
    obtain ⟨f,hD,_,φ,x,_,hSelected⟩:=hAt r
    let shoot:=fun y:ℝ=>y-φ 0-Real.pi/4
    refine ⟨f,shoot x,positiveTime f shoot 0 x,?_⟩
    obtain ⟨hQ,hT,hLower,_,_,_,hBudget,hStable,_⟩:=hD
    exact hRows L ((le_max_right _ _).trans hL) ∅ hNum hGeneric f (Nat.succ_pos r) hQ hT hLower
      hBudget Cb hStable shoot hSelected.2.1 (hSch 0 (r+1))
  choose f ψ T hFinal using hFor
  exact ⟨s,hqb,hOne,hStar,hGeom,⟨η,hNum⟩,hq₀,f,ψ,T,hFinal⟩
end EulerLean.Patch.CofinalOriginalObservableSelection
