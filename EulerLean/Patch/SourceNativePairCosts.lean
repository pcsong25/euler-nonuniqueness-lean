import EulerLean.Patch.SourceNativePairMaterialBounds
import EulerLean.Patch.SourcePairTotalCostBounds

/-! The actual four total exterior costs on the original native pair window. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairCosts
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

/-- Actual compact coefficients, including the true cross quotient and
all independently frozen labels, have the four sharp physical costs.
The remote terms are retained explicitly on the original clock. -/
theorem on_window {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hcs:C.cstar=1/8) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout S:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hS:0≤S) (hEnd:sout+Scales.tau q L n*S≤H)
    (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let μ:=canonicalTags h 1
    let b4:=fun l t=>centroid (μ n l) t
    let b:=fun j=>b4 (tag p j)
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
    let G:=fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2
    let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t)
      (fun l=>b4 l t) (pair p) (tag p i)
    let A:=fun t=>max (SourceCompanionNormWindow.spatial (d/8) b G t) (NeutralPairSourceNorms.crossRatio b F t)
    let M:=SourceCompanionNormWindow.material (d/8) b v G
    let J:=SourceCompanionNormWindow.hessian (d/8) b G
    let AR:=64*Scales.h L^Scales.beta q
    let BR:=2097152*Scales.h L^(2*Scales.beta q-1)
    let HR:=256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
    IntervalIntegrable A volume sout (sout+τ*S) ∧ IntervalIntegrable M volume sout (sout+τ*S) ∧
    IntervalIntegrable J volume sout (sout+τ*S) ∧ IntervalIntegrable (fun t=>(J t)^2) volume sout (sout+τ*S) ∧
    (∫t in sout..sout+τ*S,A t)≤160/(C.c₀^3*C.Kout^2)+AR*(τ*S) ∧
    τ*(∫t in sout..sout+τ*S,M t)≤512/(C.c₀^4*C.Kout^3)+4096/(C.c₀^3*C.Kout^2)+
      16384*(τ*Scales.h L^Scales.beta q)/(C.c₀^2*C.Kout)+τ*BR*(τ*S) ∧
    d*(∫t in sout..sout+τ*S,J t)≤1280/(C.c₀^4*C.Kout^3)+d*HR*(τ*S) ∧
    τ*d^2*(∫t in sout..sout+τ*S,(J t)^2)≤2*(14745600/(7*C.c₀^8*C.Kout^7))+2*τ*d^2*HR^2*(τ*S):=by
  have h3:=hreg.1
  have hgeom:=hreg.2.2.choose_spec.2.1
  rcases hgeom.2.1 with ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,hc0,_,_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let μ:=canonicalTags h 1
  let b4:=fun l t=>centroid (μ n l) t
  let b:=fun j=>b4 (tag p j)
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
  let G:=fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2
  let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t)
    (fun l=>b4 l t) (pair p) (tag p i)
  have hd:0<d:=Scales.d_pos q L n
  have htau:0<τ:=Scales.tau_pos q L n
  have hm:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hm2:=Real.rpow_pos_of_pos (Scales.h_pos L) (2*Scales.beta q-1)
  have hR:=Real.rpow_pos_of_pos (Scales.R_pos L n) (Scales.nu q-3)
  by_cases hzero:S=0
  · subst S
    dsimp only
    simp only [mul_zero,add_zero,intervalIntegral.integral_same]
    refine ⟨IntervalIntegrable.refl,IntervalIntegrable.refl,IntervalIntegrable.refl,IntervalIntegrable.refl,?_,?_,?_,?_⟩ <;> positivity
  have hSp:0<S:=lt_of_le_of_ne hS (Ne.symm hzero)
  have he:=BootstrapOutgoingPairGeometry.entry_mem hreg hn hout
  have hH:0<H:=(add_pos_of_nonneg_of_pos he.1 (mul_pos htau hSp)).trans_le hEnd
  obtain ⟨D,hD,hG,hbc,hvc,hTube,hPoint⟩:=SourceNativePairMaterialBounds.total_data
    hreg hH hcs hL hScale hδ hcone hn hout hMargin p
  have hTime {t:ℝ} (ht:t∈Ioo sout (sout+τ*S)):t∈Ioo sout H:=⟨ht.1,ht.2.trans_le hEnd⟩
  have hcross:=SourceNativePairMaterialBounds.cross_continuous hreg hδ hcone hn hout p
  have hc:=SourceCanonicalCompanionSharp.separation_controls hreg hn hout hEnd
  have hMain:=SourcePairTotalCostBounds.physical_costs (Scales.Gamma_pos q L n) hd
    (by rfl:τ=d^2/Scales.Gamma q L n) hS hK hc0 (by norm_num:(0:ℝ)<3/4) hm.le
    (by positivity:0≤64*Scales.h L^Scales.beta q)
    (by positivity:0≤2097152*Scales.h L^(2*Scales.beta q-1))
    (by positivity:0≤256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
    (fun t=>‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖) hc.1 hc.2 b v
    (fun j=>(hbc j).mono (fun _ ht=>hTime ht)) (fun i=>(hvc i).mono (fun _ ht=>hTime ht)) G hD hG
    (fun t ht j x hx=>hTube t (hTime ht) j x hx)
    (NeutralPairSourceNorms.crossRatio b F) (hcross.mono (fun _ ht=>hTime ht))
    (fun t ht=>SourceNativePairSpatialNorms.cross_ratio hreg hL hScale hδ hcone hn hout
      (Ioo_subset_Icc_self (hTime ht)) hMargin p)
    (by
      intro t ht i j x hx
      have hh:=hPoint t (hTime ht) i j x hx
      simpa only [show (6144/(3/4):ℝ)=8192 by norm_num] using hh)
  dsimp only at hMain ⊢
  refine ⟨hMain.1,hMain.2.1,hMain.2.2.1,hMain.2.2.2.1,hMain.2.2.2.2.1,?_,hMain.2.2.2.2.2.2.1,hMain.2.2.2.2.2.2.2⟩
  exact hMain.2.2.2.2.2.1.trans_eq (by field_simp [hc0.ne',hK.ne'];ring)

/-- Literal physical essential norms of the actual gradient, actual
frozen material derivative and actual spatial Hessian. Raw finiteness
is established in the extended range on every interior physical time. -/
theorem literal_norms {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H) (hH:0<H)
    (hcs:C.cstar=1/8) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (ht:t∈Ioo sout H) (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let d:=Scales.d q L n
    let μ:=canonicalTags h 1
    let b4:=fun l t=>centroid (μ n l) t
    let b:=fun j=>b4 (tag p j)
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
    let G:=fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2
    let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t)
      (fun l=>b4 l t) (pair p) (tag p i)
    let U:=SourceExteriorNormIdentification.neighborhood (d/8) b t
    let a:=eLpNorm (fun x=>G (t,x)) ⊤ ((volume:Measure Plane).restrict U)
    let m:=Finset.univ.sup (fun i:Fin 2=>eLpNorm (fun x=>fderiv ℝ G (t,x) (1,v i t)) ⊤
      ((volume:Measure Plane).restrict U))
    let j:=eLpNorm (fun x=>fderiv ℝ (fun y=>G (t,y)) x) ⊤ ((volume:Measure Plane).restrict U)
    a=ENNReal.ofReal (SourceCompanionNormWindow.spatial (d/8) b G t) ∧
    m=ENNReal.ofReal (SourceCompanionNormWindow.material (d/8) b v G t) ∧
    j=ENNReal.ofReal (SourceCompanionNormWindow.hessian (d/8) b G t) ∧ a<⊤ ∧ m<⊤ ∧ j<⊤:=by
  obtain ⟨D,hD,hG,hb,hv,hTube,_⟩:=SourceNativePairMaterialBounds.total_data hreg hH hcs hL hScale hδ hcone hn hout hMargin p
  have hh:=SourceCompanionNormWindow.literal_norms (div_pos (Scales.d_pos q L n) (by norm_num))
    (fun j t=>centroid (canonicalTags h 1 n (tag p j)) t)
    (fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>canonicalTags h 1 k l t)
      (fun l=>centroid (canonicalTags h 1 n l) t) (pair p) (tag p i))
    (fun z:ℝ×Plane=>fderiv ℝ (CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n)
      strength (canonicalTags h 1 n) (h.evolution 1).vorticity (pair p) z.1) z.2)
    hD hG (hTube t ht)
  exact ⟨hh.1,hh.2.1,hh.2.2,hh.1.trans_lt ENNReal.ofReal_lt_top,
    hh.2.1.trans_lt ENNReal.ofReal_lt_top,hh.2.2.trans_lt ENNReal.ofReal_lt_top⟩

end EulerLean.Patch.SourceNativePairCosts
