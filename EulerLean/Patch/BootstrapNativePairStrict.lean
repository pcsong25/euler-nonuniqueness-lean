import EulerLean.Patch.BootstrapNativePairRawConcentration
import EulerLean.Patch.SourceNativePairImprovement

/-! Simultaneous strict pair geometry and actual concentration at every
closed native outgoing query, with a separate true singleton entry. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNativePairStrict
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapOutgoingPairReference BootstrapArcMaterial BootstrapStaticCompatibility SourceCanonicalCompanionSharp
open scoped ENNReal Topology

/-- The stronger fixed-K floor pays the genuine signed midpoint price,
at the original reference constants, before all analytic allowances. -/
theorem cone_price {ε K:ℝ} (hε:0<ε) (hεmax:ε≤1/16)
    (hK:8192/ε≤K):1600/((1/8:ℝ)^3*K^2)+32/((1/8:ℝ)^2*K^2)<ε/512:=by
  have h8192:(0:ℝ)<8192/ε:=by positivity
  have hKpos:0<K:=h8192.trans_le hK
  have hKE:8192≤K*ε:=(div_le_iff₀ hε).mp hK
  have hBig:131072≤K:=by
    have hh:=mul_le_mul_of_nonneg_left hεmax hKpos.le
    linarith only [hh,hKE]
  have hSq:=mul_le_mul_of_nonneg_left hKE hKpos.le
  have hMain:(821248:ℝ)/K^2<ε/512:=by
    apply (div_lt_iff₀ (sq_pos_of_pos hKpos)).mpr
    nlinarith only [hSq,hBig]
  exact (by field_simp [hKpos.ne'];ring :
    1600/((1/8:ℝ)^3*K^2)+32/((1/8:ℝ)^2*K^2)=821248/K^2).trans_lt hMain

def Improvement {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (h:Pair q L N hq)
    (n:ℕ) (tout T:ℝ) (e:Circle):Prop:=
  let b:=BootstrapFinitePair.centers h 1 n
  let y:=GeneralPairs.q (b T)
  let len:=C.Kout*d q L n+(Gamma q L n/d q L n)*(T-tout)
  (∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (T/tau q L n)
    (tags h 1 n i T)≤C.Cpair ∧ SourceEssentialSupport.essentialSupport (tags h 1 n i T)⊆
      Metric.ball (center (tags h 1 n i T)) (pairRadius h n tout*d q L n)) ∧
  (2*C.c₀*len< inner ℝ y (e:Plane) ∧ ‖y‖<(C.C₀/2)*len ∧
    |inner ℝ y (perp (e:Plane))|<(C.ε₀/2)*inner ℝ y (e:Plane)) ∧
  ∀p:Fin 2,‖(b T (tag p 0)-b T (tag p 1))-(b tout (tag p 0)-b tout (tag p 1))‖<
    (C.ε₀/2)*d q L n

private theorem canonical_centers {q L H:ℝ} {N n:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) {t:ℝ} (ht:t∈Icc (0:ℝ) H):
    (fun i=>centroid (canonicalTags h 1 n i) t)=BootstrapFinitePair.centers h 1 n t:=by
  funext i
  exact integral_congr_ae ((((on_unit h hg.1 1).2.2 n i).2.2 t
    ⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩).mono
      (fun x hx=>congrArg (fun w:ℝ=>w • x) hx))

/-- No desired concentration or cone is a premise. The same raw static
factory, native matching and original prehistory supply the positive
window. At zero duration the true arc entry allowance is used instead. -/
theorem eventually_on_regime {q E:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hv:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hCarc:1≤C.Carc) (hCarcPair:C.Carc≤C.Cpair)
    (hcs:C.cstar=1/8) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) (hc:C.c₀=1/8) (hC:C.C₀=32) (hε:C.ε₀≤1/16)
    (hK:max 1024 (8192/C.ε₀)≤C.Kout) (hE:0<E):
    ∀ᶠL:ℝ in atTop,∀{H tout T Rpair CpRaw Cgrow target:ℝ}{N n:ℕ}{hq:1<q}{h:Pair q L N hq},
      Regime C B r h H→ArcOutput C r h H→n≤N→
      outgoing q L N n H C.hStar C.Rout (tags h)=some tout→T∈Icc tout H→
      Rpair<3*(1/128:ℝ)/4→CpRaw≤C.Cpair→E≤target→
      BootstrapOrderedPairParameters.PairAt q L C.ε₀ C.Kout (entryAllowance (2*C.Carc))
        Rpair CpRaw Cgrow target→∀turn:ℕ→Circle,Matched C r h H turn→
      Improvement C h n tout T (turn n*r.baseDirection):=by
  have heps:0<C.ε₀:=by
    rcases hv.1 with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,heps⟩
    exact heps
  have hK16:16≤C.Kout:=(by norm_num:(16:ℝ)≤1024).trans ((le_max_left _ _).trans hK)
  have hPrice:1600/(C.c₀^3*C.Kout^2)+32/(C.c₀^2*C.Kout^2)<C.ε₀/512:=by
    rw [hc]
    exact cone_price heps hε ((le_max_right _ _).trans hK)
  have hεc:C.ε₀/512≤C.c₀/4:=by rw [hc];linarith only [hε]
  have hεC:C.ε₀/512≤C.C₀/32:=by rw [hC];linarith only [hε]
  have hεt:C.ε₀/512≤C.c₀*C.ε₀/64:=by rw [hc];ring_nf;exact le_rfl
  have hεself:C.ε₀/512≤C.ε₀:=by linarith only [heps]
  filter_upwards [BootstrapNativePairRawConcentration.eventually_on_regime h3 hv B hCarc hcs hU hδ ha hk hK16 hE,
    BootstrapNativePairConcentration.eventually_entry h3 C hCarc hcs ha,
    SourceNativePairImprovement.eventually_on_entries h3 hv B hU hδ ha hk
      ((by norm_num:(1:ℝ)≤16).trans hK16) (hε.trans (by norm_num)) (div_pos heps (by norm_num))
      hεc hεC hεt hεself hPrice] with L hRaw hEntry hCone
  intro H tout T Rpair CpRaw Cgrow target N n hq h hg hArc hn hout hT hR hCp hET hPair turn hm
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg hn hout
  have hCanonical:=hCone hg turn hm hn hout hT
  dsimp only at hCanonical
  have hb (t:ℝ) (ht:t∈Icc (0:ℝ) H) (i:Fin 4):
      centroid (canonicalTags h 1 n i) t=BootstrapFinitePair.centers h 1 n t i:=
    congrFun (canonical_centers hg ht) i
  simp only [hb T ⟨he.1.trans hT.1,hT.2⟩,hb tout he] at hCanonical
  refine ⟨?_,hCanonical⟩
  by_cases hz:T=tout
  · subst T
    intro i
    exact ⟨((hEntry hg hArc hn hout i).1).trans hCarcPair,(hEntry hg hArc hn hout i).2⟩
  have hPositive:tout<T:=lt_of_le_of_ne hT.1 (Ne.symm hz)
  let S:=(T-tout)/tau q L n
  have hs:0<S:=div_pos (sub_pos.mpr hPositive) (tau_pos q L n)
  have hend:tout+tau q L n*S=T:=by dsimp only [S];field_simp [(tau_pos q L n).ne'];ring
  have hOut:=hRaw hg hArc hn hout hs hend.le hT.2 hET hPair turn hm
  have hp:=BootstrapNativePairRawConcentration.quantity hg hn hout hT.2 hend.le (turn n) hOut
  have hc':=BootstrapNativePairRawConcentration.strict_core hg ha hn hout hR hT.2 hend.le (turn n) hOut
  intro i
  have hq':=(hp S ⟨hs.le,le_rfl⟩ i).trans hCp
  have hs':=hc' S ⟨hs.le,le_rfl⟩ i
  simpa only [hend] using And.intro hq' hs'

end EulerLean.Patch.BootstrapNativePairStrict
