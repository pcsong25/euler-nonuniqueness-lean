import EulerLean.Patch.BootstrapOutgoingPairRemote
import EulerLean.Patch.BootstrapOutgoingPairReference
import EulerLean.Patch.SourceOutgoingPairComparison
import EulerLean.Patch.NormalizedSourceReceiverGeometry
import EulerLean.Scales.SourceEtaSmall

/-! Equations (5.6) and (5.7) with the native Euler probabilities and the
actual unit-time exterior trajectory. All sufficiently large scales work
for every cutoff, every genuine outgoing option and all available prefixes. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingPairComparison
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry Definition41 BootstrapSectionTimes SourceNormalizationJetsC1 BootstrapOutgoingPairReference
open scoped ENNReal Topology

def Bounds {q L : ℝ} {N : ℕ} {hq : 1<q} (h:Pair q L N hq) (n:ℕ) (tin S K C_D C_G:ℝ)
    (z:ℝ→Configuration) : Prop :=
  let τ:=tau q L n
  let dₙ:=d q L n
  let μ:=canonicalTags h 1 n
  let ν:=SourceNormalizationExteriorC1.components tin τ dₙ μ
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin
  let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let δm₁:=fun s=>GeneralPairs.m₁ (y s)-dₙ⁻¹ • c (time tin τ s)-GeneralPairs.m₁ (z s)
  let δm₂:=fun s=>GeneralPairs.m₂ (y s)-dₙ⁻¹ • c (time tin τ s)-GeneralPairs.m₂ (z s)
  let Ev:=fun s=>max ‖δd₁ s‖ ‖δd₂ s‖
  let Em:=fun s=>max ‖δm₁ s‖ ‖δm₂ s‖
  let ζ:=max (Ev 0) (Em 0)
  let E:=(eta q L n)^2
  let M:=HierarchyRemoteClockCapsC1.clockCap q L n
  let Fv:=fun s=>C_D*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+E*((K+s)^4)⁻¹+M*(1+Ev s))
  let Fm:=fun s=>C_D*(Ev s+E+M*(K+s))+C_D*(((K+s)^3)⁻¹+M)*Em s
  ((∀s∈Icc (0:ℝ) S,∀i,Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
    Integrable (fun x:Plane=>ν i s x • x) volume ∧ y s i=dₙ⁻¹ • TransportMoment.centroid (μ i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    ContinuousOn Ev (Icc 0 S) ∧ ContinuousOn Em (Icc 0 S) ∧
    (∀a∈Icc (0:ℝ) S,∀b∈Icc a S,Ev b≤Ev a+∫s in a..b,Fv s) ∧
    (∀a∈Icc (0:ℝ) S,∀b∈Icc a S,Em b≤Em a+∫s in a..b,Fm s) ∧
    ∀s∈Ico (0:ℝ) S,∀ε>0,
      (∀ᶠl:ℝ in 𝓝[>] 0,(Ev (s+l)-Ev s)/l≤Fv s+ε) ∧
      (∀ᶠl:ℝ in 𝓝[>] 0,(Em (s+l)-Em s)/l≤Fm s+ε)) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    ∀s∈Icc (0:ℝ) S,Ev s≤C_G*(ζ+E+M*s) ∧ Em s≤C_G*((ζ+E)*(1+s)+M*(s+s^2))

private theorem eventually_margins {q δ:ℝ} (hq:3≤q) (hδ:0<δ) :
    ∀ᶠ L:ℝ in atTop,Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧
      136*Scales.h L^beta q<δ ∧ ∀n:ℕ,2*d q L n≤δ*R L n := by
  filter_upwards [eventually_scale_admissible hq,ConcentricMarginParameters.eventually_margin (half_pos hδ) 272,
    ConcentricMarginParameters.eventually_margin (half_pos hδ) (8*(1:ℝ))] with L hScale hSmall hCore
  have hL:0≤L:=(L_pos_of_log_eight_le hScale.1).le
  have hh:Scales.h L≤1:=by rw [Scales.h,Real.exp_le_one_iff];exact neg_nonpos.mpr hL
  have hpow:=Real.rpow_le_self_of_le_one (Scales.h_pos L).le hh (one_lt_beta hq).le
  refine ⟨hScale.1,hScale.2,by linarith only [hSmall,hpow,hδ],fun n=>?_⟩
  have hm:=NormalizedSourceReceiverGeometry.physical_radius_margin hq hL (by norm_num:0≤(1:ℝ)) hδ hCore n
  linarith only [hm,d_pos q L n]

/-- Both constants depend only on the fixed comparison data. An arbitrary
genuine normalized outgoing orbit may be rotated by any single circle
element to compare with the two pairs. The growth bounds use the actual
section discrepancy. -/
theorem exists_comparison {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive)
    (hK:16≤C.Kout) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ C_D≥(1:ℝ),∃ C_G≥(1:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N n:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
        {H tin S:ℝ},Regime C B r h H → n≤N →
        outgoing q L N n H C.hStar C.Rout (tags h)=some tin → 0≤S → tin+tau q L n*S≤H →
        ∀{a:ℝ} {u:ℝ→VortexState},NormalizedOrbit C.Kout a u → ∀turn:Circle,
          Bounds h n tin S C.Kout C_D C_G (SourceArcCenteredReference.reference turn u) := by
  obtain ⟨hδ,_,_,_,_,_,_,_,_,_,hp,_,_,_,_,_,hc,_,_⟩:=hC
  obtain ⟨C_D,hD,C_G,hG,hAll⟩:=SourceOutgoingPairComparison.exists_constants C.Kout (1/2)
    (min C.c₀ (1/2)) (8*C.Cpair) hK (by norm_num) le_rfl (lt_min hc (by norm_num))
    (mul_nonneg (by norm_num) hp.le)
  refine ⟨C_D,hD,C_G,hG,?_⟩
  filter_upwards [eventually_margins h3 hδ] with L hLarge
  intro N n hq B r h H tin S hg hn hout hS hEnd a u hOrbit turn
  have hf:=on_unit h hg.1 1
  have hH:=hg.2.2.choose_spec.2.1.1
  have htin:=BootstrapOutgoingPairGeometry.entry_mem hg hn hout
  have hRemote:=BootstrapOutgoingPairRemote.on_window hg hLarge.1 hLarge.2.1 hLarge.2.2.1
    (hLarge.2.2.2 n) hArc hcone hn hout hS hEnd
  have hStep (s:ℝ) (hs:s∈Ioo (0:ℝ) S) := BootstrapOutgoingPairGeometry.at_time hg hArc hcone hK hn
    hout hs.1.le ((add_le_add_right (mul_le_mul_of_nonneg_left hs.2.le (tau_pos q L n).le) tin).trans hEnd)
  have hL:0≤L:=(L_pos_of_log_eight_le hLarge.1).le
  have hη:eta q L n≤1:=(SourceEtaSmall.eta_le_etaStar h3 hL n).trans (etaStar_le_one h3 hL)
  let W:=fun s=>Metric.closedBall (reference h 1 (time tin (tau q L n) s)+(R L n:Plane)) (2*C.δloc*R L n)
  have hi:=disk_properties h 1 n
  obtain ⟨ha,hu,hA,hV,hU,hC,hR,hDir⟩:=hOrbit
  have hRaw:=hAll (T:=1) (by norm_num) (d_pos q L n) (Gamma_pos q L n) (τ:=tau q L n) rfl hS
    htin.1 (hEnd.trans hH.2) hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (canonicalTags h 1 n) (initial h 1 n)
    (fun i=>(hf.2.2 n i).1) (fun i=>(hi i).1 1) (fun i=>(hi i).1 ⊤) (fun i=>(hi i).2.2.2)
    (fun i=>(hf.2.2 n i).2.1) (fun i=>Eventually.of_forall (hi i).2.1) (fun i=>(hi i).2.2.1)
    ha u hu hA hV hU hC hR hDir turn (fun _=>pairRadius h n tin) (fun s=>min C.c₀ (1/2)*(C.Kout+s))
    (fun _=>HierarchyRemoteClockCapsC1.gradientCap q L) (fun _=>HierarchyRemoteClockCapsC1.hessianCap q L n)
    (fun s hs=>(hStep s hs).1) (fun s hs=>⟨(hStep s hs).2.1,(hStep s hs).2.2.1,(hStep s hs).2.2.2.1⟩)
    (fun s hs=>(hStep s hs).2.2.2.2.1) W (fun s hs=>(hRemote.2.2 s hs).2.2.1)
    (fun s hs=>(hRemote.2.2 s hs).2.2.2.1) (fun s hs=>(hRemote.2.2 s hs).2.2.2.2.1)
    (fun s hs x hx=>((hRemote.2.2 s hs).2.2.2.2.2 x hx).1)
    (fun s hs x hx=>((hRemote.2.2 s hs).2.2.2.2.2 x hx).2.1)
    (fun s hs x hx=>((hRemote.2.2 s hs).2.2.2.2.2 x hx).2.2.1)
    ((eta q L n)^2) (HierarchyRemoteClockCapsC1.clockCap q L n) (sq_nonneg _)
    (pow_le_one₀ (eta_pos q L n).le hη) hRemote.1.le
    (fun s hs=>⟨le_rfl,(hStep s hs).2.2.2.2.2,(hRemote.2.2 s hs).1,(hRemote.2.2 s hs).2.1⟩)
  exact ⟨hRaw.1,hRaw.2 hRemote.2.1⟩

end EulerLean.Patch.BootstrapOutgoingPairComparison
