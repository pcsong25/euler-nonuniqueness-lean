import EulerLean.Patch.OriginalDonorScaleChoice
import EulerLean.Patch.OriginalOrdinaryArcApplication
import EulerLean.Patch.OriginalOrdinaryArcPastCoverage

/-! All reference and comparison constants for an ordinary donor are
chosen at the already selected K and outgoing orbit. The cover constant
dominates both the reference diameter and the outgoing full-age cost.
The requested outgoing error and hierarchy scale are chosen afterwards. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFixedOrdinaryArcFamily
open Set Filter Euler Vortex Scales ConfigurationField
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

structure Arc where
  εref : ℝ
  reference : ℝ→VortexState
  Ta : ℝ
  Tplus : ℝ
  b : ℝ
  rotation : Circle
  δarc : ℝ
  cstar : ℝ
  Cgeometry : ℝ
  CArc : ℝ
  Ctime : ℝ
  Cstate : ℝ
  Rpair : ℝ
  Cpair : ℝ
  Cgrowth : ℝ
  cAux : ℝ
  CgeometryAux : ℝ
  CArcAux : ℝ
  Ccover : ℝ

def ReferenceData (hStar K ap rn a : ℝ) (u : ℝ→VortexState) (P : Arc) : Prop :=
  0<P.εref ∧ FixedPositiveReferenceArcHelper.IncomingReferenceData hStar P.εref P.reference ∧
  0<P.Ta ∧ Intrinsic.R (P.reference P.Ta).1 (P.reference P.Ta).2=8*K^2 ∧
  P.Ta<P.Tplus ∧ 0<P.b ∧ P.b<P.Ta ∧ P.Ta+P.b<P.Tplus ∧
  RotationNormalization.rotateState P.rotation (u 0)=P.reference P.Ta ∧
  (∀ s∈Ioi (max a ((-P.εref)-P.Ta)),P.reference (P.Ta+s)=RotationNormalization.rotateState P.rotation (u s)) ∧
  0<P.δarc ∧ 0<P.cstar ∧ 4≤P.Cgeometry ∧ 1≤P.CArc ∧ 0<P.Ctime ∧ 0<P.Cstate ∧
  0<P.Rpair ∧ P.Rpair<3*rn/4 ∧ P.Rpair≤ap/64 ∧ 1≤P.Cpair ∧ 1≤P.Cgrowth ∧
  0<P.cAux ∧ P.cAux≤1/8 ∧ 4≤P.CgeometryAux ∧ 1≤P.CArcAux ∧
  2≤P.Ccover ∧ P.Cgeometry≤P.Ccover ∧
  ∀ y : Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet P.Tplus
    (fun t=>centralState (P.reference t).1 (P.reference t).2))≤2*P.δarc →
    ∀ i l : Fin 4,‖y i-y l‖≤2*P.Ccover

def EntrySmall (q L B C threshold : ℝ) : Prop :=
  ∀ n : ℕ,∀ t∈Icc (0:ℝ) 1,SelectedTriggeredLevelErrorSmallHelper.stateError q L B
      (HierarchySourceActionIntegralC1.actionConstant (2*C)) (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) n t≤threshold

def Ready (q L B δ rn ap c C Cfr hStar sEnt K threshold target : ℝ)
    (u : ℝ→VortexState) (P : Arc) (N : ℕ) {hq₀ : 1<q}
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (p : Parameters q L B N)
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
  (∀ ψ : ℝ,OriginalOrdinaryArcOutgoing.OrdinaryStages q L P.Tplus P.Ta P.b P.δarc P.cstar P.Cgeometry P.CArc
    P.Ctime P.Cstate C K hStar δ rn ap P.Rpair P.Cpair P.Cgrowth threshold target P.reference u P.rotation N
    (eT ψ).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ)) ∧
  OriginalOrdinaryArcPrefixes.OnFamily q L B δ rn ap C c Cfr hStar sEnt P.Tplus (min P.δarc (1/8))
    P.cAux P.CgeometryAux P.CArcAux (max P.CArc P.CArcAux) u P.reference N eQ p eT

theorem exists_later {q B δ rn ap c C Cfr hStar sEnt K a C₀ : ℝ}
    (h : OriginalDonorScaleChoice.Admissible q rn ap δ) (hK : OriginalDonorScaleChoice.minimum B h≤K)
    (ha : a<0) (u : ℝ→VortexState) (hSrc : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (hh : 0<hStar) (hhMax : hStar<1/16) (hC : 1≤C) :
    ∃ P : Arc,ReferenceData hStar K ap rn a u P ∧ ∀ target>0,∃ threshold>0,∀ Lrequest : ℝ,
      ∃ L₀≥Lrequest,∀ L≥L₀,EntrySmall q L B C threshold ∧
      ∀ {ε η : ℝ} (degrees : Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees →
      ∀ {N : ℕ} {hq₀ : 1<q}
        (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
        (p : Parameters q L B N)
        (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
      QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
      LowerMatchingData q L B N p u eQ eT → Ready q L B δ rn ap c C Cfr hStar sEnt K threshold target u P N eQ p eT := by
  obtain ⟨hSol,hA,hV,hU,hC₀,hR,hOut,_⟩ := hSrc
  obtain ⟨εref,hεref,v,hRef,Ta,hTa,hRadius,Tplus,hLong,b,hb,hba,hEnd,Q,hRot,hFuture,
    δarc,hArc,cstar,hStar,Cgeo,hGeo,CArc,hCArc,Ctime,hTime,Cstate,hState,Rp,hRp,hRpRn,hRpAp,
    Cp,hCp,Cg,hCg,hFull⟩ :=
    OriginalDonorScaleChoice.ordinary_at B h hK ha u hSol hA hV hU hC₀ hR hOut hh hhMax hC
  have hTplus := (hTa.trans hLong).le
  obtain ⟨cAux,hcAux,hac,CgAux,hCgAux,CArcAux,hCArcAux,hBoth⟩ :=
    OriginalOrdinaryArcApplication.exists_threshold (c:=c) (Cfr:=Cfr) (sEnt:=sEnt) h.exponent h.macro_pos h.macro_le
      h.radius_pos h.radius_le h.separation_pos h.separation_le hC hTplus hArc hCArc hεref hh hhMax.le
      u v Q hRef (fun target htarget=>by
        obtain ⟨threshold,hSmall,hFactory⟩ := hFull target htarget
        exact ⟨threshold,hSmall,fun Lbase=>by
          obtain ⟨L₀,hL₀,h₀,hLater⟩ := hFactory Lbase
          exact ⟨L₀,hL₀,h₀,fun L hL=>⟨(hLater L hL).1,(hLater L hL).2.1,
            fun N _ p eT=> (hLater L hL).2.2 N p eT⟩⟩⟩)
  obtain ⟨Cd,hCd,hDiameter⟩ := OriginalOrdinaryArcPastCoverage.exists_diameter_bound (δarc:=δarc) hTplus hεref v hRef
  let P : Arc := ⟨εref,v,Ta,Tplus,b,Q,δarc,cstar,Cgeo,CArc,Ctime,Cstate,Rp,Cp,Cg,cAux,CgAux,CArcAux,max Cd Cgeo⟩
  refine ⟨P,⟨hεref,hRef,hTa,hRadius,hLong,hb,hba,hEnd,hRot,hFuture,hArc,hStar,hGeo,hCArc,hTime,hState,
    hRp,hRpRn,hRpAp,hCp,hCg,hcAux,hac,hCgAux,hCArcAux,hCd.trans (le_max_left _ _),le_max_right _ _,?_⟩,?_⟩
  · intro y hy i l
    exact (hDiameter y hy i l).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  · intro target ht
    obtain ⟨th,hth,hLater⟩ := hBoth target ht
    refine ⟨th,hth,?_⟩
    intro Lrequest
    obtain ⟨L₀,h₀,_,hLater⟩ := hLater Lrequest
    exact ⟨L₀,h₀,fun L hL=>⟨(hLater L hL).2.2.1,(hLater L hL).2.2.2⟩⟩

end EulerLean.Patch.OriginalFixedOrdinaryArcFamily
