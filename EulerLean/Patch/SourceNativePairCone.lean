import EulerLean.Patch.SourceNativeEntryMidpoint
import EulerLean.Patch.BootstrapOutgoingPairGeometry
import EulerLean.Foundation.FinitePlaneACIntegralEquation

/-! Original physical affine midpoint increment and strict outgoing cone. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairCone
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

/-- Actual original AC/FTC integrates the entry-relative signed rate at
all closed tested times, including the entry itself. -/
theorem increment {q L ε:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout T:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hT:T∈Icc sout H)
    (hSmall:∀age∈Icc (0:ℝ) 1,SourceNativeEntryMidpoint.price q L C n age≤ε)
    (hFeedback:64*C.C₀*(C.Kout*Scales.tau q L n*Scales.h L^Scales.beta q+
      Scales.h L^Scales.beta q)≤ε):
    let μ:=canonicalTags h 1
    let b:=fun u i=>centroid (μ n i) u
    let y:=fun u=>GeneralPairs.q (b u)
    let d:=Scales.d q L n
    let v:=Scales.Gamma q L n/d
    let w0:=-kernel (d⁻¹ • GeneralPairs.d₁ (b sout))+kernel (d⁻¹ • GeneralPairs.d₂ (b sout))
    ‖y T-y sout-(v*(T-sout)) • w0‖≤2*ε*v*(T-sout):=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1
  let b:=fun u i=>centroid (μ n i) u
  let y:=fun u=>GeneralPairs.q (b u)
  let d:=Scales.d q L n
  let v:=Scales.Gamma q L n/d
  let g:=Scales.h L^Scales.beta q
  let w0:=-kernel (d⁻¹ • GeneralPairs.d₁ (b sout))+kernel (d⁻¹ • GeneralPairs.d₂ (b sout))
  have hd:0<d:=Scales.d_pos q L n
  have hv0:0<v:=div_pos (Scales.Gamma_pos q L n) hd
  have hg0:0<g:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have he:=BootstrapOutgoingPairGeometry.entry_mem ⟨h3,hv,turn,hm,hg,hcmp⟩ hn hout
  have hu:=on_unit h h3 1
  have hCent (i:Fin 4):=CanonicalCentroidC1.centroid_c1 (by norm_num:(0:ℝ)<1) hu.1 hu.2.1
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (hu.2.2 n i).1 (memLp_one_iff_integrable.mp ((disk_properties h 1 n i).1 1))
    (disk_properties h 1 n i).2.2.2 (hu.2.2 n i).2.1
  have hyAC:AbsolutelyContinuousOnInterval y sout T:=by
    have hh:=(((hCent 0).2.1.add (hCent 2).2.1).sub ((hCent 1).2.1.add (hCent 3).2.1)).const_smul (1/2:ℝ)
    have hq:AbsolutelyContinuousOnInterval y 0 1:=TransportMoment.absolutelyContinuousOnInterval_congr hh (by
      intro u _
      dsimp only [y,b,GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂]
      simp only [Complex.real_smul,Pi.add_apply,Pi.sub_apply]
      norm_num
      ring)
    exact hq.mono (by
      rw [uIcc_of_le hT.1,uIcc_of_le (by norm_num:(0:ℝ)≤1)]
      exact Icc_subset_Icc he.1 (hT.2.trans hg.1.2))
  have hPoint (u:ℝ) (huT:u∈Ioo sout T):HasDerivAt y (deriv y u) u ∧ ‖deriv y u-v • w0‖≤2*ε*v:=by
    have hU:u∈Icc (0:ℝ) H:=⟨he.1.trans huT.1.le,huT.2.le.trans hT.2⟩
    have hb:b u=BootstrapFinitePair.centers h 1 n u:=by
      funext i
      exact integral_congr_ae (((hu.2.2 n i).2.2 u ⟨hU.1,hU.2.trans hg.1.2⟩).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
    have hstage:BootstrapSectionTimes.inStage q L N n H C.hStar C.Rout (tags h) 1 .pair u:=⟨rfl,sout,huT.1.le,hout⟩
    have hUpper:‖y u‖≤C.C₀*(C.Kout*d+v*(u-sout)):=by
      dsimp only [y]
      rw [hb]
      exact ((hg.2.2 1 n hn u hU).2.2.2.2.2.2 hstage sout hout).1.2.1
    have hAge:u-sout∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr huT.1.le,by linarith only [hU.2,hg.1.2,he.1]⟩
    have hRate:=SourceNativeEntryMidpoint.rate ⟨h3,hv,turn,hm,hg,hcmp⟩ hL hScale hδ hcone hn
      ⟨huT.1,huT.2.trans_le hT.2⟩ hout
    have hC0:0≤C.C₀:=by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hC0,_⟩:=hg.2.1
      exact hC0.le
    have hFeedback':64*g*C.C₀*(C.Kout*d+v)≤ε*v:=by
      have hh:=mul_le_mul_of_nonneg_right hFeedback hv0.le
      have hid:(64*C.C₀*(C.Kout*Scales.tau q L n*g+g))*v=64*g*C.C₀*(C.Kout*d+v):=by
        dsimp only [v,d,Scales.tau]
        field_simp [(Scales.Gamma_pos q L n).ne']
      rw [hid] at hh
      exact hh
    have hRemote:64*g*‖y u‖≤ε*v:=by
      calc
        _≤64*g*(C.C₀*(C.Kout*d+v*(u-sout))):=mul_le_mul_of_nonneg_left hUpper (by positivity)
        _≤64*g*(C.C₀*(C.Kout*d+v)):=by gcongr;exact (mul_le_mul_of_nonneg_left hAge.2 hv0.le).trans_eq (mul_one v)
        _=64*g*C.C₀*(C.Kout*d+v):=by ring
        _≤ε*v:=hFeedback'
    refine ⟨hRate.1,?_⟩
    have hh:=hRate.2.trans (add_le_add (mul_le_mul_of_nonneg_left (hSmall _ hAge) hv0.le) hRemote)
    exact hh.trans_eq (by ring)
  have hJet:∀ᵐu∂((volume:Measure ℝ).restrict (Ioo sout T)),HasDerivAt y (deriv y u) u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u huT
    exact (hPoint u huT).1
  have hI:=FinitePlaneACIntegralEquation.plane_integrable hT.1 hyAC hJet
  have hDi:IntervalIntegrable (deriv y) volume sout T:=(intervalIntegrable_iff_integrableOn_Icc_of_le hT.1).mpr hI
  have hFTC:=PlanarACIntegralEquation.eq_integral hT.1 hyAC hI hJet T ⟨hT.1,le_rfl⟩
  have hCompare:=intervalIntegral.integral_mono_on_of_le_Ioo hT.1
    (hDi.sub (intervalIntegrable_const (c:=v • w0))).norm
    (intervalIntegrable_const (c:=2*ε*v)) (fun u huT=>(hPoint u huT).2)
  calc
    _=‖∫u in sout..T,deriv y u-v • w0‖:=by
      change ‖y T-y sout-(v*(T-sout)) • w0‖=_
      rw [intervalIntegral.integral_sub hDi intervalIntegrable_const,intervalIntegral.integral_const,hFTC]
      simp only [smul_smul]
      congr 1
      module
    _≤∫u in sout..T,‖deriv y u-v • w0‖:=intervalIntegral.norm_integral_le_integral_norm hT.1
    _≤∫_u in sout..T,2*ε*v:=hCompare
    _=_:=by rw [intervalIntegral.integral_const,smul_eq_mul];ring

/-- Fixed entry projections, with the measured unit direction unchanged. -/
def EntryData (C:Constants) (e:Plane) (D:ℝ) (y0 w:Plane):Prop:=
  2*C.c₀*D≤ inner ℝ y0 e ∧ 2*C.c₀≤ inner ℝ w e ∧
  ‖y0‖≤(C.C₀/2)*D ∧ ‖w‖≤C.C₀/2 ∧
  |inner ℝ y0 (perp e)|≤(C.ε₀/2)*inner ℝ y0 e ∧
  |inner ℝ w (perp e)|≤(C.ε₀/2)*inner ℝ w e

/-- Elementary projection geometry after the actual affine error is paid.
The entry margins concern only the original entry, never a desired future cone. -/
theorem strict_geometry {C:Constants} (hC:C.positive) {ε D s:ℝ}
    (hD:0<D) (hs:0≤s) (hεc:ε≤C.c₀/4) (hεC:ε≤C.C₀/8)
    (hεt:ε≤C.c₀*C.ε₀/16) (heps:C.ε₀≤1)
    {y y0 w e:Plane} (he:‖e‖=1) (hEntry:EntryData C e D y0 w)
    (hError:‖y-(y0+s • w)‖≤2*ε*s):
    C.c₀*(D+s)< inner ℝ y e ∧ ‖y‖<C.C₀*(D+s) ∧
      |inner ℝ y (perp e)|<C.ε₀*inner ℝ y e:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,hC0,hEp⟩:=hC
  obtain ⟨hp0,hpw,hn0,hnw,ht0,htw⟩:=hEntry
  let x:=y0+s • w
  let F:=D+s
  let P:=inner ℝ x e
  let R:=‖y-x‖
  have hF:0<F:=by dsimp only [F];linarith only [hD,hs]
  have hR:0≤R:=norm_nonneg _
  have hP:P=inner ℝ y0 e+s*inner ℝ w e:=by dsimp only [P,x];rw [inner_add_left,real_inner_smul_left]
  have hPbase:2*C.c₀*F≤P:=by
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
  have hRC:R≤(C.C₀/4)*F:=by
    have hh:=mul_le_mul_of_nonneg_right hεC hs
    dsimp only [R,F,x] at *
    nlinarith only [hError,hh,mul_pos hC0 hD]
  have hPar:C.c₀*F< inner ℝ y e:=by nlinarith only [hPbase,hPlower,hRc,mul_pos hc hF]
  have hBaseNorm:‖x‖≤(C.C₀/2)*F:=by
    have hh:=norm_add_le y0 (s • w)
    rw [norm_smul,Real.norm_of_nonneg hs] at hh
    have hw:=mul_le_mul_of_nonneg_left hnw hs
    dsimp only [x,F]
    nlinarith only [hh,hn0,hw]
  have hNorm:‖y‖≤R+‖x‖:=by
    have hh:=norm_add_le (y-x) x
    simpa only [sub_add_cancel] using hh
  have hUpper:‖y‖<C.C₀*F:=by nlinarith only [hNorm,hBaseNorm,hRC,mul_pos hC0 hF]
  have hBaseTrans:|inner ℝ x (perp e)|≤(C.ε₀/2)*P:=by
    have hh:=abs_add_le (inner ℝ y0 (perp e)) (s*inner ℝ w (perp e))
    rw [abs_mul,abs_of_nonneg hs] at hh
    have hw:=mul_le_mul_of_nonneg_left htw hs
    dsimp only [x]
    rw [inner_add_left,real_inner_smul_left,hP]
    nlinarith only [hh,ht0,hw]
  have hTe:|inner ℝ (y-x) (perp e)|≤R:=by
    have hh:=abs_real_inner_le_norm (y-x) (perp e)
    simpa only [NeighborBootstrap.norm_perp,he,mul_one] using hh
  have hTrans:|inner ℝ y (perp e)|≤(C.ε₀/2)*P+R:=by
    have hh:=abs_add_le (inner ℝ x (perp e)) (inner ℝ (y-x) (perp e))
    rw [←inner_add_left,←add_sub_assoc,add_sub_cancel_left] at hh
    exact hh.trans (add_le_add hBaseTrans hTe)
  have hRSmall:R≤(C.ε₀/16)*P:=by
    have hh:=mul_le_mul_of_nonneg_right hεt hs
    have hRF:R≤(C.c₀*C.ε₀/8)*F:=by
      dsimp only [R,F,x] at *
      nlinarith only [hError,hh,mul_pos (mul_pos hc hEp) hD]
    calc
      _≤(C.c₀*C.ε₀/8)*F:=hRF
      _=(C.ε₀/16)*(2*C.c₀*F):=by ring
      _≤(C.ε₀/16)*P:=mul_le_mul_of_nonneg_left hPbase (by positivity)
  have hWeighted:=mul_le_mul_of_nonneg_left hPlower hEp.le
  have hER:=mul_le_mul_of_nonneg_right heps hR
  have hPositive:=mul_pos hEp hPpos
  refine ⟨hPar,hUpper,?_⟩
  nlinarith only [hTrans,hWeighted,hER,hRSmall,hPositive]

/-- The remote linear growth is paid on the original physical interval. -/
def feedback (q L:ℝ) (C:Constants) (n:ℕ):ℝ:=
  64*C.C₀*(C.Kout*Scales.tau q L n*Scales.h L^Scales.beta q+Scales.h L^Scales.beta q)

theorem eventually_feedback {q ε:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hε:0<ε):
    ∀ᶠL:ℝ in atTop,∀n:ℕ,feedback q L C n<ε:=by
  obtain ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,_,hC0,_⟩:=hC
  let B:=64*C.C₀*C.Kout
  have hB:0≤B:=by dsimp only [B];positivity
  have hDecay:Tendsto (fun L:ℝ=>64*C.C₀*Scales.h L^Scales.beta q) atTop (𝓝 0):=by
    have he:Tendsto (fun L:ℝ=>Real.exp (-Scales.beta q*L)) atTop (𝓝 0):=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (Scales.beta_pos h3))).mpr tendsto_id)
    have heq:(fun L:ℝ=>64*C.C₀*Scales.h L^Scales.beta q)=
        (fun L:ℝ=>64*C.C₀*Real.exp (-Scales.beta q*L)):=by
      funext L
      have hh:Scales.h L^Scales.beta q=Real.exp (-Scales.beta q*L):=by
        rw [Scales.h,←Real.exp_mul]
        congr 1
        ring
      rw [hh]
    rw [heq]
    simpa only [mul_zero] using he.const_mul (64*C.C₀)
  filter_upwards [Scales.ReferenceBox.eventually_all_small h3 hB (half_pos hε),
    hDecay.eventually (gt_mem_nhds (half_pos hε))] with L hw hg
  intro n
  have hBound:feedback q L C n≤B*Scales.ReferenceBox.width q L n+64*C.C₀*Scales.h L^Scales.beta q:=by
    dsimp only [feedback,B,Scales.ReferenceBox.width]
    nlinarith only [mul_nonneg hB (sq_nonneg (Scales.eta q L n))]
  linarith only [hBound,hw.2 n,hg]

/-- One L pays both costs before ALL indices, after the fixed K margin. -/
theorem eventually_margins {q ε:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hε:0<ε)
    (hK:1600/(C.c₀^3*C.Kout^2)+32/(C.c₀^2*C.Kout^2)<ε):
    ∀ᶠL:ℝ in atTop,∀n:ℕ,
      (∀age∈Icc (0:ℝ) 1,SourceNativeEntryMidpoint.price q L C n age<ε) ∧ feedback q L C n<ε:=by
  have hCp:0≤C.Cpair:=hC.2.2.2.2.2.2.2.2.2.2.1.le
  filter_upwards [SourceNativeEntryMidpoint.eventually_price h3 C hCp hK,
    eventually_feedback h3 C hC hε] with L hp hf
  exact fun n=>⟨hp n,hf n⟩

/-- The SAME measured direction and actual original entry give strict
parallel, upper and transverse bounds on EVERY closed outgoing prefix. -/
theorem on_entry {q L ε:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout T:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hT:T∈Icc sout H)
    (turn:ℕ→Circle) (_hMatched:Matched C r h H turn)
    (hεc:ε≤C.c₀/4) (hεC:ε≤C.C₀/8) (hεt:ε≤C.c₀*C.ε₀/16)
    (hSmall:∀age∈Icc (0:ℝ) 1,SourceNativeEntryMidpoint.price q L C n age≤ε)
    (hFeedback:feedback q L C n≤ε)
    (hEntry:
      let b:=fun u i=>centroid (canonicalTags h 1 n i) u
      let d:=Scales.d q L n
      let w0:=-kernel (d⁻¹ • GeneralPairs.d₁ (b sout))+kernel (d⁻¹ • GeneralPairs.d₂ (b sout))
      EntryData C ((turn n*r.baseDirection:Circle):Plane) (C.Kout*d) (GeneralPairs.q (b sout)) w0):
    let b:=fun u i=>centroid (canonicalTags h 1 n i) u
    let y:=GeneralPairs.q (b T)
    let e:=((turn n*r.baseDirection:Circle):Plane)
    let len:=C.Kout*Scales.d q L n+(Scales.Gamma q L n/Scales.d q L n)*(T-sout)
    C.c₀*len< inner ℝ y e ∧ ‖y‖<C.C₀*len ∧ |inner ℝ y (perp e)|<C.ε₀*inner ℝ y e:=by
  have heps:C.ε₀≤1:=by
    obtain ⟨h3,hv,turn0,hm0,hg,hcmp⟩:=hreg
    exact (Lemma42Definition41.entry h3 hv hδ hm0 hg).1.trans (by norm_num)
  have hC:=hreg.2.1.1
  obtain ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hC
  have hh:=increment hreg hL hScale hδ hcone hn hout hT hSmall hFeedback
  have hs:0≤(Scales.Gamma q L n/Scales.d q L n)*(T-sout):=
    mul_nonneg (div_pos (Scales.Gamma_pos q L n) (Scales.d_pos q L n)).le (sub_nonneg.mpr hT.1)
  apply strict_geometry hreg.2.1.1 (mul_pos hK (Scales.d_pos q L n)) hs hεc hεC hεt heps
    (Circle.norm_coe (turn n*r.baseDirection)) hEntry
  convert hh using 1
  · congr 1
    module
  · ring

end EulerLean.Patch.SourceNativePairCone
