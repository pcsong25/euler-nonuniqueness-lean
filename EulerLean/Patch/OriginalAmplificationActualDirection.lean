import EulerLean.Patch.ActualMeasuredDonorHistory
import EulerLean.Patch.OriginalActualSectionTransfer

/-! Correct the transmitted angle on the measured original parameter
family. A real lift of the reference enters through its chart identity.
Every corrected donor has the true auxiliary scattering direction and
retains the entire original material history at its measured time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationActualDirection
open Set Euler Vortex Scales ConfigurationField CorrectedEnergyStatic OriginalDonorHistoryWindow
open OriginalAmplificationState OriginalAmplificationMeasuredArc OriginalActualSectionTransfer
open OriginalFixedOrdinaryArcFamily OriginalMeasuredDirection OriginalOrdinaryArcStages
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open scoped Topology

theorem full_phase {q L Tplus Ta b δarc cstar Cgeo CArc Ctime Cstate C K δ rn ap
    Rp Cp Cg target T ta α β:ℝ} {N k:ℕ} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    {uRef u:ℝ→VortexState} {Q:Circle} (he:Circle.exp α=Circle.exp β)
    (h:FullArcData q L Tplus Ta b δarc cstar Cgeo CArc Ctime Cstate C K δ rn ap Rp Cp Cg target
      T ta α uRef u Q N k Ω μ) :
    FullArcData q L Tplus Ta b δarc cstar Cgeo CArc Ctime Cstate C K δ rn ap Rp Cp Cg target
      T ta β uRef u Q N k Ω μ := by
  simpa only [FullArcData,sub_zero,he] using h

def Represents {s:Settings} {N k:ℕ} {hq₀:1<s.q} (f:FiniteFamily s N hq₀) (ψ θRef:ℝ→ℝ) : Prop :=
  let n:=k+1
  let ta:=positiveTime f ψ n
  let μ:=fun x=>f.tags (ψ x) 1
  ∀ x φ,axes s.q s.L n (μ x) (ta x)=FullChartSmooth.inverseTuple
    ((action s.q s.L n (μ x) (ta x),unstable s.q s.L n (μ x) (ta x),stable s.q s.L n (μ x) (ta x)),
      (φ,offset s.q s.L n (μ x) (ta x))) → Circle.exp (θRef x)=Circle.exp φ*s.P.rotation

theorem on_arcs {s:Settings} {N k:ℕ} {hq₀:1<s.q} (f:FiniteFamily s N hq₀) (ψ sout θRef:ℝ→ℝ)
    {a C₀ arcTarget:ℝ} (hq:3≤s.q) (hk:k+1≤N) (ha:a<0) (hK:1024≤s.K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData s.K a C₀ s.u)
    (hP:ReferenceData s.hStar s.K s.ap s.rn a s.u s.P)
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered)
    (hTiny:arcTarget≤1/32768) (hPaid:arcTarget≤s.target/(1+432*(s.K+1)))
    (hUnit:s.Cs*OriginalSectionSchedule.duration s.q s.L (k+1) N≤1)
    (hFrame:ArcFamily f ψ k arcTarget sout) (hRef:Continuous θRef) (hRep:Represents (k:=k) f ψ θRef) :
    let n:=k+1
    let ta:=positiveTime f ψ n
    let μ:=fun x=>f.tags (ψ x) 1
    ∃ θ:ℝ→ℝ,Continuous θ ∧ (∀x,|θ x-θRef x|≤1/256) ∧
      (∀x,(Circle.exp (θ x):Plane)=ExitMap.exitDirection (sectionState s.q s.L (ta x) (sout x) n (μ x n))) ∧
      ∀x,∃ζ≥(0:ℝ),ζ+(eta s.q s.L n)^2≤s.target ∧
        History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N k
          ⟨ta x,sout x,s.P.Tplus,s.P.Cgeometry,s.P.Rpair,s.P.Cpair,s.P.Cgrowth,ζ,Circle.exp (θ x)⟩
          (f.vorticities (ψ x) 1) (μ x) (f.initialTags (ψ x)) s.u := by
  let n:=k+1
  let ta:=positiveTime f ψ n
  let H:=fun x=>time (ta x) (tau s.q s.L n) s.P.Tplus
  let μ:=fun x=>f.tags (ψ x) 1
  let base:=fun x=>θRef x-Complex.arg (s.P.rotation:Plane)
  have hb:Continuous base:=hRef.sub continuous_const
  have he (x:ℝ) : base x+Complex.arg (s.P.rotation:Plane)=θRef x:=sub_add_cancel _ _
  have hR (x:ℝ) : Circle.exp (base x)*s.P.rotation=Circle.exp (θRef x):=by
    rw [←Circle.exp_arg s.P.rotation,←Circle.exp_add,he x]
  obtain ⟨hψ,hta,hsout,_,hAt⟩:=hFrame
  obtain ⟨_,_,_,_,_,_,hbTa,_,hMatch,_,_,_,_,_,_,_,_,_,_,_,hCg,_⟩:=hP
  have hFull (x:ℝ) : FullArcData s.q s.L s.P.Tplus s.P.Ta s.P.b s.P.δarc s.P.cstar s.P.Cgeometry
      s.P.CArc s.P.Ctime s.P.Cstate s.C s.K s.δ s.rn s.ap s.P.Rpair s.P.Cpair s.P.Cgrowth arcTarget
      (H x) (ta x) (base x) s.P.reference s.u s.P.rotation N k (f.vorticities (ψ x) 1) (μ x) := by
    obtain ⟨_,_,_,_,_,hArc,_⟩:=hAt x
    obtain ⟨_,_,_,_,_,_,Φ,hΦ,_,hData⟩:=hArc
    apply full_phase (α:=Φ (ta x)) _ hData
    apply mul_right_cancel (b:=s.P.rotation)
    exact (hRep x _ (hΦ (ta x) ⟨(hAt x).1.le,le_rfl⟩)).symm.trans (hR x).symm
  have hs (x:ℝ) : sout x∈Icc (0:ℝ) (s.P.Ta+s.P.b) :=by
    have h:=(hAt x).2.2.2.2.2.2.1
    exact ⟨(sub_nonneg.mpr hbTa.le).trans h.1.le,h.2.le⟩
  obtain ⟨θ,hθ,hAtθ⟩:=ActualMeasuredScatteringDirection.on_original_sections hq hk f.p (s.u 0) hTag ha hK hSource hMatch
    ψ ta base sout H hψ hta hb hsout (fun x=>(hAt x).2.2.2.2.2.2.2.2.2.2.1.le)
    (fun x=>(hAt x).2.2.2.2.2.2.2.2.2.2.2.1.trans hUnit) hFull (hTiny.trans_lt (by norm_num)) hs
    (fun x=>(hAt x).2.2.2.2.2.2.2.1)
  let Δ:=fun x=>s.P.Cstate*arcError s.q s.L s.P.Tplus s.P.cstar s.P.Cgeometry s.P.CArc s.C
    (ta x) (base x) s.P.reference n (μ x)
  have hΔ (x:ℝ) : 4*Δ x≤arcTarget :=by
    obtain ⟨_,_,_,_,_,_,_,hE,_⟩:=(hFull x).2.2
    exact (le_max_right _ _).trans hE
  have hDistance (x:ℝ) : ‖(Circle.exp (θRef x):Plane)-(Circle.exp (θ x):Plane)‖≤144*Δ x :=by
    have hd:=(hAtθ x).2.2
    rw [←(hAtθ x).1,hR x,norm_sub_rev] at hd
    exact hd
  refine ⟨θ,hθ,?_,fun x=>(hAtθ x).1,?_⟩
  · intro x
    have hδ:0≤Δ x:=by linarith only [norm_nonneg ((Circle.exp (θRef x):Plane)-(Circle.exp (θ x):Plane)),hDistance x]
    have h:=(hAtθ x).2.1
    rw [he x] at h
    change |θ x-θRef x|≤72*Real.pi*Δ x at h
    have hp:=mul_le_mul_of_nonneg_right (show 72*Real.pi≤288 by linarith only [Real.pi_lt_four]) hδ
    linarith only [h,hp,hΔ x,hTiny]
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,Φ,hΦ,ζ,hζ,hE,hHist⟩:=hAt x
    let v:Donor:=⟨ta x,sout x,s.P.Tplus,s.P.Cgeometry,s.P.Rpair,s.P.Cpair,s.P.Cgrowth,ζ,Circle.exp (Φ (ta x))*s.P.rotation⟩
    let v':=ActualMeasuredDonorHistory.actualDonor s.K (θRef x) (θ x) v
    have hRot:v.rotation=Circle.exp (θRef x):=(hRep x _ (hΦ (ta x) ⟨(hAt x).1.le,le_rfl⟩)).symm
    have hNew:=ActualMeasuredDonorHistory.of_history (θActual:=θ x) ha hK hSource v hCg hRot hHist
    have hGuard:=ActualMeasuredScatteringDirection.paid_target (by linarith only [hK] : 1≤s.K)
      (hΔ x) (hDistance x) hPaid
    refine ⟨v'.ζ,add_nonneg hζ (mul_nonneg (by linarith only [hK]) (norm_nonneg _)),?_,hNew.2⟩
    change (ζ+12*(s.K+1)*‖(Circle.exp (θRef x):Plane)-(Circle.exp (θ x):Plane)‖)+(eta s.q s.L n)^2≤s.target
    linarith only [hGuard,hE]

end EulerLean.Patch.OriginalAmplificationActualDirection
