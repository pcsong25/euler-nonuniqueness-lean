import EulerLean.Patch.SourceNeutralCompanionSharp
import EulerLean.Patch.BootstrapStageMaterial

/-! Both literal signed companion fields on the original canonical finite pair. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceCanonicalCompanionSharp
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open scoped ENNReal Topology

def tag (p i : Fin 2) : Fin 4 := if p=0 then (if i=0 then 0 else 2) else (if i=0 then 1 else 3)
def pair (p : Fin 2) : Finset (Fin 4) := if p=0 then {0,2} else {1,3}
def midpoint (ρ : Fin 4→Plane→ℝ) (p : Fin 2) : Plane :=
  (CorrectedEnergyStatic.center (ρ (tag p 0))+CorrectedEnergyStatic.center (ρ (tag p 1)))/2

private theorem field_eq (Γ : ℝ) (μ : Fin 4→ℝ→Plane→ℝ) (t : ℝ) (p : Fin 2) :
    CanonicalPairCompanionMaterialC1.field Γ strength μ (pair p) t =
      SourceNeutralCompanionSharp.field Γ (fun i=>μ (tag (1-p) i) t) := by
  have h0 : (Finset.univ\({0,2}:Finset (Fin 4)))={1,3}:=by decide
  have h1 : (Finset.univ\({1,3}:Finset (Fin 4)))={0,2}:=by decide
  funext x
  fin_cases p <;>
    simp [pair,tag,CanonicalPairCompanionMaterialC1.field,SourceNeutralCompanionSharp.field,h0,h1,strength,sub_eq_add_neg]

private theorem near_midpoint {d : ℝ} (_hd : 0<d) (a b x : Plane)
    (hab : ‖a-b‖≤2*d) (hx : x∈Metric.closedBall a (d/4)) :
    x∈Metric.closedBall ((a+b)/2) (5*d/4) := by
  have he : a-(a+b)/2=(a-b)/2:=by ring
  have hn : ‖a-(a+b)/2‖≤d:=by
    rw [he,norm_div]
    norm_num only [Complex.norm_two]
    linarith only [hab]
  rw [Metric.mem_closedBall,dist_eq_norm] at hx ⊢
  linarith only [hx,hn,norm_sub_le_norm_sub_add_norm_sub x a ((a+b)/2)]

/-- Current probabilities are derived from the same original transport.
Both signs are literal: companions are (1,3) for (0,2), and conversely. -/
theorem at_time {T : ℝ} {Ω : ℝ→Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀i,MemLp (μ₀ i) 1 volume)
    (hpos : ∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ i y)
    (hmass : ∀i,(∫y:Plane,μ₀ i y)=1)
    (t : ℝ) (ht : t∈Icc (0:ℝ) T) {Γ d ell : ℝ} (hΓ : 0≤Γ) (hd : 0<d)
    (hfar : 4*d≤ell)
    (hcore : ∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ i) t) (d/4)→μ i t y=0)
    (hlen : ∀p:Fin 2,‖centroid (μ (tag p 0)) t-centroid (μ (tag p 1)) t‖≤2*d)
    (hsep : ell≤‖midpoint (fun i=>μ i t) 0-midpoint (fun i=>μ i t) 1‖)
    (p j : Fin 2) (x : Plane) (hx : x∈Metric.closedBall (centroid (μ (tag p j)) t) (d/4)) :
    let V:=CanonicalPairCompanionMaterialC1.field Γ strength μ (pair p) t
    HasFDerivAt V (fderiv ℝ V x) x ∧
    HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) x) x ∧
    ‖V x‖≤40*Γ*d/ell^2 ∧ ‖fderiv ℝ V x‖≤320*Γ*d/ell^3 ∧
    ‖fderiv ℝ (fderiv ℝ V) x‖≤3840*Γ*d/ell^4 := by
  have hp (i : Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    (hflow.inverse_at t ht) (htr i t ht) (memLp_one_iff_integrable.mp (h1 i)) (hpos i)
  have hm (i : Fin 4) : (∫y:Plane,μ i t y)=1:=(hp i).2.2.trans (hmass i)
  have hmid : ell≤‖midpoint (fun i=>μ i t) p-midpoint (fun i=>μ i t) (1-p)‖ := by
    fin_cases p
    · exact hsep
    · change ell≤‖midpoint (fun i=>μ i t) 1-midpoint (fun i=>μ i t) 0‖
      rwa [norm_sub_rev]
  have hball : x∈Metric.closedBall (midpoint (fun i=>μ i t) p) (5*d/4) := by
    fin_cases j
    · exact near_midpoint hd _ _ x (hlen p) hx
    · have hb:=near_midpoint hd _ _ x (by rw [norm_sub_rev];exact hlen p) hx
      change x∈Metric.closedBall ((centroid (μ (tag p 0)) t+centroid (μ (tag p 1)) t)/2) (5*d/4)
      change x∈Metric.closedBall ((centroid (μ (tag p 1)) t+centroid (μ (tag p 0)) t)/2) (5*d/4) at hb
      rwa [add_comm] at hb
  dsimp only
  rw [field_eq]
  exact SourceNeutralCompanionSharp.pair_neighborhood hΓ hd hfar
    (fun i=>μ (tag (1-p) i) t) (fun i=>(hp _).1) (fun i=>(hp _).2.1) (fun i=>hm _)
    (fun i=>hcore _) (hlen (1-p)) _ x hmid hball


/-- Proven physical pair geometry; every field is derived by pair_geometry. -/
structure PairGeometryData {q L : ℝ} {N : ℕ} {hq : 1<q}
    (C : Constants) (h : Pair q L N hq) (n : ℕ) (sout t : ℝ) : Prop where
  radius_pos : 0<pairRadius h n sout
  radius_le : pairRadius h n sout≤3/128
  receiving : 8*(pairRadius h n sout*Scales.d q L n)≤Scales.d q L n/4
  first : (3/4:ℝ)*Scales.d q L n≤‖GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n t)‖ ∧
    ‖GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n t)‖≤2*Scales.d q L n
  second : (3/4:ℝ)*Scales.d q L n≤‖GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n t)‖ ∧
    ‖GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n t)‖≤2*Scales.d q L n
  separation : 4*Scales.d q L n≤‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
  cone : C.c₀*(C.Kout*Scales.d q L n+(Scales.Gamma q L n/Scales.d q L n)*(t-sout))≤
    ‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
  core : ∀i:Fin 4,SourceEssentialSupport.essentialSupport (tags h 1 n i t)⊆
    Metric.ball (BootstrapFinitePair.centers h 1 n t i) (pairRadius h n sout*Scales.d q L n)

/-- Actual entry-defined radius, both physical pair lengths and open cores.
The same ordinary native packet covers the top, time zero and both endpoints. -/
theorem pair_geometry {q L : ℝ} {N : ℕ} {hq : 1<q}
    {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    {h : Pair q L N hq} {H : ℝ} (hreg : Regime C B r h H)
    (hδ : C.δarc≤1/128) (hcone : 4≤C.c₀*C.Kout)
    {n : ℕ} (hn : n≤N) {sout t : ℝ} (ht : t∈Icc (0:ℝ) H) (hst : sout≤t)
    (hout : BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout) :
    PairGeometryData C h n sout t := by
  obtain ⟨h3,hv,turn,hm,hg,hcmp⟩:=hreg
  have hentry:=Lemma42Definition41.entry h3 hv hδ hm hg
  have hstage : BootstrapSectionTimes.inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=
    ⟨rfl,sout,hst,hout⟩
  have hp:=(hg.2.2 1 n hn t ht).2.2.2.2.2.2 hstage sout hout
  let d:=Scales.d q L n
  have hd : 0<d:=Scales.d_pos q L n
  have hh:=hentry.2 n hn sout hout
  have heps:=mul_le_mul_of_nonneg_right hentry.1 hd.le
  have hmin : 0<min ‖GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n sout)‖
      ‖GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n sout)‖:=by
    apply lt_min <;> linarith only [hh.1.1,hh.2.1,hd]
  have hr : 0<pairRadius h n sout:=div_pos hmin (mul_pos (by norm_num) hd)
  have hrad := (Lemma42StageGeometry.receiving_radii hentry hn hout).2.2
  have hlen1 : (3/4:ℝ)*d≤‖GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n t)‖ ∧
      ‖GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n t)‖≤2*d:=by
    have hrev:=norm_sub_norm_le (GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n sout))
      (GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n t))
    rw [norm_sub_rev] at hrev
    constructor <;>
    linarith only [norm_sub_norm_le (GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n t))
      (GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n sout)),hh.1.1,hh.1.2,hp.1.2.2.2.1,heps,hd,hrev]
  have hlen2 : (3/4:ℝ)*d≤‖GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n t)‖ ∧
      ‖GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n t)‖≤2*d:=by
    have hrev:=norm_sub_norm_le (GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n sout))
      (GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n t))
    rw [norm_sub_rev] at hrev
    constructor <;>
    linarith only [norm_sub_norm_le (GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n t))
      (GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n sout)),hh.2.1,hh.2.2,hp.1.2.2.2.2.1,heps,hd,hrev]
  have hfar : 4*d≤‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc0,_,_⟩:=hv.1
    have hc:=SourcePairStageGeometry.cone_lower hd.le hc0.le hcone
      (div_nonneg (Scales.Gamma_pos q L n).le hd.le) (sub_nonneg.mpr hst) hp.1.1
    exact hc.trans (by simpa only [Circle.norm_coe,mul_one] using
      real_inner_le_norm (GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)) ((turn n*r.baseDirection:Circle):Plane))
  have hrle:= (Lemma42StageGeometry.receiving_radii hentry hn hout).1
  have hnorm:=real_inner_le_norm (GeneralPairs.q (BootstrapFinitePair.centers h 1 n t))
    (((turn n)*r.baseDirection:Circle):Plane)
  rw [Circle.norm_coe,mul_one] at hnorm
  exact ⟨hr,by linarith only [hrle],by linarith only [hrad,hd],hlen1,hlen2,hfar,hp.1.1.trans hnorm,hp.2⟩

/-- Native Definition 4.1 pair geometry supplies every spatial prerequisite,
including the initial top and both closed endpoints. No additional scale floor. -/
theorem on_regime {q L : ℝ} {N : ℕ} {hq : 1<q}
    {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    {h : Pair q L N hq} {H : ℝ} (hreg : Regime C B r h H)
    (hδ : C.δarc≤1/128) (hcone : 4≤C.c₀*C.Kout)
    {n : ℕ} (hn : n≤N) {sout t : ℝ} (ht : t∈Icc (0:ℝ) H) (hst : sout≤t)
    (hout : BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (p j : Fin 2) (x : Plane)
    (hx : x∈Metric.closedBall (BootstrapFinitePair.centers h 1 n t (tag p j)) (Scales.d q L n/4)) :
    let Γ:=Scales.Gamma q L n
    let d:=Scales.d q L n
    let ell:=‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
    let V:=CanonicalPairCompanionMaterialC1.field Γ strength (canonicalTags h 1 n) (pair p) t
    HasFDerivAt V (fderiv ℝ V x) x ∧
    HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) x) x ∧
    ‖V x‖≤40*Γ*d/ell^2 ∧ ‖fderiv ℝ V x‖≤320*Γ*d/ell^3 ∧
    ‖fderiv ℝ (fderiv ℝ V) x‖≤3840*Γ*d/ell^4 := by
  obtain ⟨h3,hv,turn,hm,hg,hcmp⟩:=hreg
  have hgeom:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn ht hst hout
  have ht1 : t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.1.2⟩
  have hunit:=on_unit h h3 1
  have he (i : Fin 4):=((hunit.2.2 n i).2.2 t ht1)
  have hb (i : Fin 4):centroid (canonicalTags h 1 n i) t=BootstrapFinitePair.centers h 1 n t i:=
    integral_congr_ae ((he i).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  let d:=Scales.d q L n
  have hd : 0<d:=Scales.d_pos q L n
  have hrad : pairRadius h n sout*d≤d/4:=by
    have hrpos:=mul_nonneg hgeom.radius_pos.le hd.le
    linarith only [hgeom.receiving,hrpos]
  have hcore (i : Fin 4):∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (canonicalTags h 1 n i) t) (d/4)→canonicalTags h 1 n i t y=0:=by
    rw [hb]
    apply vanishes_off h3 1 n i ht1
    exact (hgeom.core i).trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrad))
  have hl (k : Fin 2):‖centroid (canonicalTags h 1 n (tag k 0)) t-
      centroid (canonicalTags h 1 n (tag k 1)) t‖≤2*d:=by
    rw [hb,hb]
    fin_cases k
    · exact hgeom.first.2
    · exact hgeom.second.2
  have hfar:=hgeom.separation
  have hmid : midpoint (fun i=>canonicalTags h 1 n i t) 0-
      midpoint (fun i=>canonicalTags h 1 n i t) 1=GeneralPairs.q (BootstrapFinitePair.centers h 1 n t):=by
    change (centroid (canonicalTags h 1 n 0) t+centroid (canonicalTags h 1 n 2) t)/2-
      (centroid (canonicalTags h 1 n 1) t+centroid (canonicalTags h 1 n 3) t)/2=_
    simp only [hb,GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂]
  exact at_time hunit.1 (canonicalTags h 1 n) (initial h 1 n) (fun i=>(hunit.2.2 n i).1)
    (fun i=>(disk_properties h 1 n i).1 1) (fun i=>Eventually.of_forall (disk_properties h 1 n i).2.1)
    (fun i=>(disk_properties h 1 n i).2.2.1) t ht1 (Scales.Gamma_pos q L n).le hd hfar hcore hl
    (by rw [hmid]) p j x (by rwa [hb])


/-- The actual midpoint separation is continuous on every tested pair prefix
and obeys the ORIGINAL physical cone, so physical_costs applies unchanged. -/
theorem separation_controls {q L : ℝ} {N : ℕ} {hq : 1<q}
    {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    {h : Pair q L N hq} {H : ℝ} (hreg : Regime C B r h H)
    {n : ℕ} (hn : n≤N) {sout S : ℝ}
    (hout : BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hEnd : sout+Scales.tau q L n*S≤H) :
    let ell:=fun t=>‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
    ContinuousOn ell (Icc sout (sout+Scales.tau q L n*S)) ∧
    ∀t∈Icc sout (sout+Scales.tau q L n*S),
      C.c₀*(C.Kout*Scales.d q L n+(Scales.Gamma q L n/Scales.d q L n)*(t-sout))≤ell t := by
  obtain ⟨h3,hv,turn,hm,hg,hcmp⟩:=hreg
  have hEntry:=(BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar)
    (Rout:=C.Rout) hg.1.1 (tags h) (N-n)).2 sout
    (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have hTime (t : ℝ) (ht : t∈Icc sout (sout+Scales.tau q L n*S)) : t∈Icc (0:ℝ) H:=
    ⟨hEntry.1.trans ht.1,ht.2.trans hEnd⟩
  have hb (i:Fin 4):ContinuousOn (fun t=>BootstrapFinitePair.centers h 1 n t i) (Icc (0:ℝ) 1):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact FiniteDiskEulerContinuity.continuous_tag_moment h3 (h.evolution 1)
      (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
      (tag_transport h 1 n i) (E:=Plane) continuous_id
  constructor
  · exact ((((hb 0).add (hb 2)).div_const (2:Plane)).sub (((hb 1).add (hb 3)).div_const (2:Plane))).norm.mono
      (fun t ht=>⟨(hTime t ht).1,(hTime t ht).2.trans hg.1.2⟩)
  · intro t ht
    have hstage : BootstrapSectionTimes.inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=
      ⟨rfl,sout,ht.1,hout⟩
    have hh:=(hg.2.2 1 n hn t (hTime t ht)).2.2.2.2.2.2 hstage sout hout
    have hi:=real_inner_le_norm (GeneralPairs.q (BootstrapFinitePair.centers h 1 n t))
      (((turn n)*r.baseDirection:Circle):Plane)
    rw [Circle.norm_coe,mul_one] at hi
    exact hh.1.1.trans hi

end EulerLean.Patch.SourceCanonicalCompanionSharp
