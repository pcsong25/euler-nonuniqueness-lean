import EulerLean.Patch.BootstrapOriginalStepEvents

/-! The output of an ordinary step also holds on an interval ending at the
measured outgoing section, even when less than the full schedule is available.
The four transported disks retain their original age at this endpoint. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapObservedStep
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapScatteringDirection BootstrapMeasuredSectionClock
open SourceNormalizationJetsC1 ReceiverShootingPhaseInterval

def Patches {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (h:Pair q L N hq)
    (n:ℕ) (t:ℝ) : Prop :=
  ∀i:Fin 4,let μ:=canonicalTags h 1 n i t
    let η:=eta q L n
    let ρ:=d q L n
    let age:=t/tau q L n
    variance μ≤2*C.Cpair*(ρ*η)^2 ∧ deficit η (CanonicalSpatialRescaling.density ρ 1 μ)≤2*C.Cpair*η^2 ∧
      Integrable (fun x:Plane=>μ x*‖x-center μ‖^24) volume ∧
      (∫x:Plane,μ x*‖x-center μ‖^24)≤2*C.Cpair*(ρ^24*(η*(1+age))^8) ∧
      SourceEssentialSupport.essentialSupport μ⊆Metric.ball (center μ)
        ((2*C.Cpair+1)*(ρ*(η^(2/9:ℝ)*(1+age)^(2/5:ℝ))))

theorem patches_at {q L H t:ℝ} {N n:ℕ} {hq:1<q} {C:BootstrapRegimeGeometry.Constants}
    {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) (hn:n≤N) (hit:outgoing q L N n H C.hStar C.Rout (tags h)=some t):Patches C h n t := by
  intro i
  have ht:=BootstrapOutgoingPairGeometry.entry_mem hg hn hit
  have hpair:inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=⟨rfl,t,le_rfl,hit⟩
  have hP:=(hg.2.2.choose_spec.2.1.2.2 1 n hn t ht).2.2.1 .pair hpair i
  obtain ⟨hp,hpos,hmass,heq⟩:=BootstrapArcMaterial.probability_at hg 1 ht n i
  have hcar:=BootstrapChartMaterial.macro_carrier hg 1 ht hn i
  have hc:=SourceEssentialSupport.isCompact_essentialSupport (hp 1).aestronglyMeasurable (isCompact_closedBall _ _) hcar
  have hm:=SourceEssentialSupport.nonempty_essentialSupport (hp 1) hpos hmass
  have hP':=(BootstrapFiniteMaterial.quantity_congr heq (d_pos q L n) _ _).trans_le hP
  have ha:=div_nonneg ht.1 (tau_pos q L n).le
  obtain ⟨hv,hd,h24,hs⟩:=(BootstrapPatchQuantity.le_iff (d_pos q L n) (eta_pos q L n) ha hc hm).mp hP'
  have hi:=SourceProbabilityMoments.variance_and_twentyFourth (d_pos q L n) (hp ⊤) hcar hpos
  let radius:=d q L n*SupportScale.polynomialRadius (eta q L n) (t/tau q L n)
  have hr:0<radius:=mul_pos (d_pos q L n) (mul_pos (Real.rpow_pos_of_pos (eta_pos q L n) _)
    (Real.rpow_pos_of_pos (by linarith only [ha] : (0:ℝ)<1+t/tau q L n) _))
  have hgap:2*C.Cpair*radius<(2*C.Cpair+1)*radius:=by linarith only [hr]
  exact ⟨hv,hd,hi.2.2.2.2.2.1,h24,hs.trans (Metric.closedBall_subset_ball hgap)⟩

def Laws {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (r:Reference) (n:ℕ) (H te tout P Z Cz tol:ℝ) : Prop :=
  let τ:=tau q L n
  let ζ:=‖centered h 1 (n+1) te-referenceState r (turn h (n+1) te)‖
  ∃ts∈Ioo te tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
    MaterialCombinedGeometricStop.physicalDifference q L n (tags h) ts=C.hStar ∧
    shapeRadius q L n (tags h) tout=C.Rout ∧
    |(tout-ts)/τ-r.Ta|<tol ∧ ‖centered h 1 n tout-referenceState r (turn h n tout)‖<tol ∧
    (∀u φ:ℝ, |u|≤P*ReferenceBox.width q L n →
      HierarchySourceCurrentWeightedDefectC1.axes q L n (tags h 1) 0=FullChartSmooth.inverseTuple ((1,u,0),(φ,0)) →
      ∃Θ:ℝ,Circle.exp Θ=turn h n tout ∧ |Θ-(φ-tout/τ+Lemma510.phaseShift C r)|<tol) ∧
    Patches C h n tout ∧ ∀(Φ:Phases n) (G:Graphs n),
      (∀s∈Icc (0:ℝ) ((ts-te)/τ),At C B h n Φ G te (time te τ s)) →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi → ∀ζmax∈Icc ζ Z,
        |tout/τ-predicted q L C r n te (SignedCoefficient.H ψ)|<2*Cz/(lambda*mStar)*ζmax+tol

theorem eventually_observed {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C → 1024≤C.Kout →
    2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
    ∃Cz>0,∃Z>0,∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 → B.κ=κ → B.Λ=K.Λ →
    ∀P:ℝ,∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te tout:ℝ},
      Regime C B r h H → BootstrapOriginalLowerData.Data h P n → BootstrapDonorImpulse.InitiallyZero h →
      BootstrapOriginalAdjacentLine.InitialGap h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      outgoing q L N n H C.hStar C.Rout (tags h)=some tout → Laws C B h r n H te tout P Z Cz tol := by
  dsimp only
  intro q h3 C r hr hOut hu hδ ha hk
  obtain ⟨Cz,hCz,Z,hZ,clock⟩:=BootstrapCommonSectionClock.eventually_on_paths hκ hκmax h3 C r hr hOut hu hδ ha hk
  refine ⟨Cz,hCz,Z,hZ,?_⟩
  intro B hB hcs hw hΛ P tol htol
  let e:=min tol (r.Ta/2)
  have he:0<e:=lt_min htol (half_pos hr.2.2.1)
  filter_upwards [clock B hB hcs hw hΛ P tol htol,lemma_5_10_at_phase h3 hr B hB P hOut hu hδ ha hk e he] with L clock direction
  intro N n hq h H te tout hg dat hz gap hn donor out
  obtain ⟨te',_,hd,ts,hts,hp,law⟩:=clock hg hz dat hn gap out
  have heq:te'=te:=Option.some.inj (hd.symm.trans donor)
  subst te'
  obtain ⟨u,φ,hu₀,haxes⟩:=dat.2 n le_rfl
  obtain ⟨ts',_,hp',hflight,_,_,_,_,_,_,_,_,_,_,_,hpoint,_⟩:=direction hg hu₀ haxes hn out
  have hs:ts'=ts:=Option.some.inj (hp'.symm.trans hp)
  subst ts'
  have hpos:ts<tout:=by
    have hsmall:=abs_lt.mp hflight
    have hlt:e<r.Ta:=(min_le_right ..).trans_lt (half_lt_self hr.2.2.1)
    have hnorm:0<(tout-ts)/tau q L n:=by linarith only [hsmall.1,hlt]
    exact sub_pos.mp ((div_pos_iff_of_pos_right (tau_pos q L n)).mp hnorm)
  have hH:=hg.2.2.choose_spec.2.1.1
  refine ⟨ts,⟨hts.1,hpos⟩,hp,((BootstrapFiniteSections.positive_iff h h3 hH hn donor).mp hp).2.1,
    ((BootstrapFiniteSections.outgoing_iff h h3 hH hn hp).mp out).2.1,hflight.trans_le (min_le_left ..),
    hpoint.trans_le (min_le_left ..),?_,patches_at hg hn.le out,?_⟩
  · intro u' φ' hu' ha'
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,Θ,hΘ,hθ,_,_⟩:=direction hg hu' ha' hn out
    exact ⟨Θ,hΘ,hθ.trans_le (min_le_left ..)⟩
  · intro Φ G hats θ hθ
    exact (law Φ G hats θ hθ).2

end EulerLean.Patch.BootstrapObservedStep
