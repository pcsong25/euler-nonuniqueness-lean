import EulerLean.Patch.SourceNativePairCone
import EulerLean.Patch.BootstrapOutgoingEntryMargins

/-! Printed improved outgoing cone and both dipoles on the original clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairImprovement
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

/-- Entry surplus on the same measured direction. No future cone is an input. -/
def EntryData (C:Constants) (e:Plane) (D:ℝ) (y0 w:Plane):Prop:=
  3*C.c₀*D≤ inner ℝ y0 e ∧ 3*C.c₀≤ inner ℝ w e ∧
  ‖y0‖≤(3*C.C₀/8)*D ∧ ‖w‖≤3*C.C₀/8 ∧
  |inner ℝ y0 (perp e)|≤(3*C.ε₀/8)*inner ℝ y0 e ∧
  |inner ℝ w (perp e)|≤(3*C.ε₀/8)*inner ℝ w e

/-- Surplus at entry plus the actual integrated error yields strictly
more than the printed two/half/half improvement. -/
private theorem strict_geometry {C:Constants} (hC:C.positive) {ε D s:ℝ}
    (hD:0<D) (hs:0≤s) (hεc:ε≤C.c₀/4) (hεC:ε≤C.C₀/32)
    (hεt:ε≤C.c₀*C.ε₀/64) (heps:C.ε₀≤1)
    {y y0 w e:Plane} (he:‖e‖=1) (hEntry:EntryData C e D y0 w)
    (hError:‖y-(y0+s • w)‖≤2*ε*s):
    2*C.c₀*(D+s)< inner ℝ y e ∧ ‖y‖<(C.C₀/2)*(D+s) ∧
      |inner ℝ y (perp e)|<(C.ε₀/2)*inner ℝ y e:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,hC0,hEp⟩:=hC
  obtain ⟨hp0,hpw,hn0,hnw,ht0,htw⟩:=hEntry
  let x:=y0+s • w
  let F:=D+s
  let P:=inner ℝ x e
  let R:=‖y-x‖
  have hF:0<F:=by dsimp only [F];linarith only [hD,hs]
  have hR:0≤R:=norm_nonneg _
  have hP:P=inner ℝ y0 e+s*inner ℝ w e:=by dsimp only [P,x];rw [inner_add_left,real_inner_smul_left]
  have hPbase:3*C.c₀*F≤P:=by
    have hh:=mul_le_mul_of_nonneg_left hpw hs
    dsimp only [F]
    rw [hP]
    nlinarith only [hp0,hh]
  have hPpos:0<P:=(mul_pos (mul_pos (by norm_num) hc) hF).trans_le hPbase
  have hPe:|inner ℝ y e-P|≤R:=by
    have hh:=abs_real_inner_le_norm (y-x) e
    simpa only [inner_sub_left,he,mul_one] using hh
  have hPlower:P-R≤ inner ℝ y e:=by linarith only [(abs_le.mp hPe).1]
  have hRc:R≤(C.c₀/2)*F:=by
    have hh:=mul_le_mul_of_nonneg_right hεc hs
    dsimp only [R,F,x] at *
    nlinarith only [hError,hh,mul_pos hc hD]
  have hRC:R≤(C.C₀/16)*F:=by
    have hh:=mul_le_mul_of_nonneg_right hεC hs
    dsimp only [R,F,x] at *
    nlinarith only [hError,hh,mul_pos hC0 hD]
  have hPar:2*C.c₀*F< inner ℝ y e:=by nlinarith only [hPbase,hPlower,hRc,mul_pos hc hF]
  have hBaseNorm:‖x‖≤(3*C.C₀/8)*F:=by
    have hh:=norm_add_le y0 (s • w)
    rw [norm_smul,Real.norm_of_nonneg hs] at hh
    have hw:=mul_le_mul_of_nonneg_left hnw hs
    dsimp only [x,F]
    nlinarith only [hh,hn0,hw]
  have hNorm:‖y‖≤R+‖x‖:=by
    have hh:=norm_add_le (y-x) x
    simpa only [sub_add_cancel] using hh
  have hUpper:‖y‖<(C.C₀/2)*F:=by nlinarith only [hNorm,hBaseNorm,hRC,mul_pos hC0 hF]
  have hBaseTrans:|inner ℝ x (perp e)|≤(3*C.ε₀/8)*P:=by
    have hh:=abs_add_le (inner ℝ y0 (perp e)) (s*inner ℝ w (perp e))
    rw [abs_mul,abs_of_nonneg hs] at hh
    have hw:=mul_le_mul_of_nonneg_left htw hs
    dsimp only [x]
    rw [inner_add_left,real_inner_smul_left,hP]
    nlinarith only [hh,ht0,hw]
  have hTe:|inner ℝ (y-x) (perp e)|≤R:=by
    have hh:=abs_real_inner_le_norm (y-x) (perp e)
    simpa only [NeighborBootstrap.norm_perp,he,mul_one] using hh
  have hTrans:|inner ℝ y (perp e)|≤(3*C.ε₀/8)*P+R:=by
    have hh:=abs_add_le (inner ℝ x (perp e)) (inner ℝ (y-x) (perp e))
    rw [←inner_add_left,←add_sub_assoc,add_sub_cancel_left] at hh
    exact hh.trans (add_le_add hBaseTrans hTe)
  have hRSmall:R≤(C.ε₀/64)*P:=by
    have hh:=mul_le_mul_of_nonneg_right hεt hs
    have hRF:R≤(C.c₀*C.ε₀/32)*F:=by
      dsimp only [R,F,x] at *
      nlinarith only [hError,hh,mul_pos (mul_pos hc hEp) hD]
    have hWeighted:=mul_le_mul_of_nonneg_left hPbase (show 0≤C.ε₀/64 by positivity)
    nlinarith only [hRF,hWeighted,mul_pos (mul_pos hc hEp) hF]
  have hWeighted:=mul_le_mul_of_nonneg_left hPlower (show 0≤C.ε₀/2 by positivity)
  have hER:=mul_le_mul_of_nonneg_right heps hR
  have hPositive:=mul_pos hEp hPpos
  refine ⟨hPar,hUpper,?_⟩
  nlinarith only [hTrans,hWeighted,hER,hRSmall,hPositive]

/-- Every actual dipole retains the printed half-epsilon displacement,
on the same closed physical prefix as the midpoint. -/
private theorem dipole_drift {q L ε:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout T:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hT:T∈Icc sout H) (hε:ε≤C.ε₀)
    (hSmall:∀age∈Icc (0:ℝ) 1,SourceNativeEntryMidpoint.price q L C n age≤ε) (p:Fin 2):
    let μ:=canonicalTags h 1
    let D:=fun u=>centroid (μ n (tag p 0)) u-centroid (μ n (tag p 1)) u
    ‖D T-D sout‖<(C.ε₀/2)*Scales.d q L n:=by
  have he:=BootstrapOutgoingPairGeometry.entry_mem hreg hn hout
  have hH:H≤1:=by
    obtain ⟨_,_,_,_,hg,_⟩:=hreg
    exact hg.1.2
  have hAge:T-sout∈Icc (0:ℝ) 1:=
    ⟨sub_nonneg.mpr hT.1,by linarith only [hT.2,hH,he.1]⟩
  have hτ:0<Scales.tau q L n:=Scales.tau_pos q L n
  have hclock:Scales.tau q L n*((T-sout)/Scales.tau q L n)=T-sout:=by field_simp
  have hEnd:sout+Scales.tau q L n*((T-sout)/Scales.tau q L n)=T:=by rw [hclock];ring
  have hDrift:=SourceNativePairVector.drift hreg hL hScale hδ hcone hn hout
    (div_nonneg (sub_nonneg.mpr hT.1) hτ.le) (hEnd.le.trans hT.2) p
  rw [hEnd,hclock] at hDrift
  have hC:=hreg.2.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hCp,_,_,_,_,_,hc,hC0,hEp⟩:=hC
  have hg:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hRest:0≤32/(C.c₀^2*C.Kout^2)+40000*C.Cpair*(Scales.eta q L n)^2+
      128*Scales.tau q L n*Scales.h L^Scales.beta q:=by positivity
  have hPrice:4*(400/(C.c₀^3*C.Kout^2)+160*Scales.h L^Scales.beta q*(T-sout))≤ε:=by
    calc
      _=SourceNativeEntryMidpoint.price q L C n (T-sout)-
          (32/(C.c₀^2*C.Kout^2)+40000*C.Cpair*(Scales.eta q L n)^2+
            128*Scales.tau q L n*Scales.h L^Scales.beta q):=by
        dsimp only [SourceNativeEntryMidpoint.price]
        ring
      _≤SourceNativeEntryMidpoint.price q L C n (T-sout):=sub_le_self _ hRest
      _≤ε:=hSmall _ hAge
  have hd:0<Scales.d q L n:=Scales.d_pos q L n
  have hh:=mul_le_mul_of_nonneg_left hPrice hd.le
  have hεd:=mul_le_mul_of_nonneg_right hε hd.le
  change ‖(centroid (canonicalTags h 1 n (tag p 0)) T-centroid (canonicalTags h 1 n (tag p 1)) T)-
    (centroid (canonicalTags h 1 n (tag p 0)) sout-centroid (canonicalTags h 1 n (tag p 1)) sout)‖<_
  nlinarith only [hDrift,hh,hεd,mul_pos hEp hd]

/-- Joint strict printed midpoint and BOTH dipole inequalities, without
changing the original measured direction, entry or physical clock. -/
theorem on_entry {q L ε:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout T:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hT:T∈Icc sout H) (turn:ℕ→Circle) (_hMatched:Matched C r h H turn)
    (hεc:ε≤C.c₀/4) (hεC:ε≤C.C₀/32) (hεt:ε≤C.c₀*C.ε₀/64) (hε:ε≤C.ε₀)
    (hSmall:∀age∈Icc (0:ℝ) 1,SourceNativeEntryMidpoint.price q L C n age≤ε)
    (hFeedback:SourceNativePairCone.feedback q L C n≤ε)
    (hEntry:
      let b:=fun u i=>centroid (canonicalTags h 1 n i) u
      let d:=Scales.d q L n
      let w0:=-kernel (d⁻¹ • GeneralPairs.d₁ (b sout))+kernel (d⁻¹ • GeneralPairs.d₂ (b sout))
      EntryData C ((turn n*r.baseDirection:Circle):Plane) (C.Kout*d) (GeneralPairs.q (b sout)) w0):
    let b:=fun u i=>centroid (canonicalTags h 1 n i) u
    let y:=GeneralPairs.q (b T)
    let e:=((turn n*r.baseDirection:Circle):Plane)
    let len:=C.Kout*Scales.d q L n+(Scales.Gamma q L n/Scales.d q L n)*(T-sout)
    (2*C.c₀*len< inner ℝ y e ∧ ‖y‖<(C.C₀/2)*len ∧
      |inner ℝ y (perp e)|<(C.ε₀/2)*inner ℝ y e) ∧
    ∀p:Fin 2,‖(b T (tag p 0)-b T (tag p 1))-(b sout (tag p 0)-b sout (tag p 1))‖<
      (C.ε₀/2)*Scales.d q L n:=by
  have heps:C.ε₀≤1:=by
    obtain ⟨h3,hv,turn0,hm0,hg,hcmp⟩:=hreg
    exact (Lemma42Definition41.entry h3 hv hδ hm0 hg).1.trans (by norm_num)
  have hC:=hreg.2.1.1
  obtain ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hC
  refine ⟨?_,fun p=>dipole_drift hreg hL hScale hδ hcone hn hout hT hε hSmall p⟩
  have hh:=SourceNativePairCone.increment hreg hL hScale hδ hcone hn hout hT hSmall hFeedback
  have hs:0≤(Scales.Gamma q L n/Scales.d q L n)*(T-sout):=
    mul_nonneg (div_pos (Scales.Gamma_pos q L n) (Scales.d_pos q L n)).le (sub_nonneg.mpr hT.1)
  apply strict_geometry hreg.2.1.1 (mul_pos hK (Scales.d_pos q L n)) hs hεc hεC hεt heps
    (Circle.norm_coe (turn n*r.baseDirection)) hEntry
  convert hh using 1
  · congr 1
    module
  · ring

/-- One scale before ALL cutoffs, histories, measured entries and closed
test times. The entry surplus is derived from the actual reference matching,
never supplied as an additional future-geometric premise. -/
theorem eventually_on_entries {q ε:ℝ} (h3:3≤q) {C:Constants} {r:Reference}
    (hv:r.valid C) (B:BootstrapRegimeComparison.Constants)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (heps:C.ε₀≤1)
    (hε0:0<ε) (hεc:ε≤C.c₀/4) (hεC:ε≤C.C₀/32)
    (hεt:ε≤C.c₀*C.ε₀/64) (hε:ε≤C.ε₀)
    (hPrice:1600/(C.c₀^3*C.Kout^2)+32/(C.c₀^2*C.Kout^2)<ε):
    ∀ᶠ L:ℝ in atTop,∀{N:ℕ}{hq:1<q}{h:Pair q L N hq}{H:ℝ},
      Regime C B r h H → ∀turn:ℕ→Circle,Matched C r h H turn →
      ∀{n:ℕ},n≤N → ∀{sout T:ℝ},
      BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout → T∈Icc sout H →
      let b:=fun u i=>centroid (canonicalTags h 1 n i) u
      let y:=GeneralPairs.q (b T)
      let e:=((turn n*r.baseDirection:Circle):Plane)
      let len:=C.Kout*Scales.d q L n+(Scales.Gamma q L n/Scales.d q L n)*(T-sout)
      (2*C.c₀*len< inner ℝ y e ∧ ‖y‖<(C.C₀/2)*len ∧
        |inner ℝ y (perp e)|<(C.ε₀/2)*inner ℝ y e) ∧
      ∀p:Fin 2,‖(b T (tag p 0)-b T (tag p 1))-(b sout (tag p 0)-b sout (tag p 1))‖<
        (C.ε₀/2)*Scales.d q L n:=by
  filter_upwards [Scales.eventually_scale_admissible h3,
    SourceNativePairCone.eventually_margins h3 C hv.1 hε0 hPrice,
    BootstrapOutgoingEntryMargins.eventually_actual h3 hv B hU hδ ha hk hK heps]
    with L hL hSmall hActual
  intro N hq h H hreg turn hm n hn sout T hout hT
  have hEntry:=hActual hreg hn hout turn hm
  have he:=BootstrapOutgoingPairGeometry.entry_mem hreg hn hout
  have hH:H≤1:=by
    obtain ⟨_,_,_,_,hg,_⟩:=hreg
    exact hg.1.2
  have hu:=on_unit h h3 1
  have hb:(fun i=>centroid (canonicalTags h 1 n i) sout)=BootstrapFinitePair.centers h 1 n sout:=by
    funext i
    exact integral_congr_ae (((hu.2.2 n i).2.2 sout ⟨he.1,he.2.trans hH⟩).mono
      fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  apply on_entry hreg hL.1 hL.2 ha hk hn hout hT turn hm hεc hεC hεt hε
    (fun age hAge=>(hSmall n).1 age hAge |>.le) (hSmall n).2.le
  dsimp only
  rw [hb]
  dsimp only [EntryData]
  dsimp only at hEntry
  refine ⟨?_,hEntry.2.1,?_,hEntry.2.2.1,hEntry.1.2.2,hEntry.2.2.2⟩
  · simpa only [mul_assoc] using hEntry.1.1
  · nlinarith only [hEntry.1.2.1]

end EulerLean.Patch.SourceNativePairImprovement
