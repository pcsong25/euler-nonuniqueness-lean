import EulerLean.Patch.SourceNativeCompanionNorms
import EulerLean.Patch.SourceCompanionNormWindow

/-! The four actual companion norm costs in the native physical outgoing stage. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativeCompanionCosts
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

theorem on_regime {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout S:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hS:0≤S) (hEnd:sout+Scales.tau q L n*S≤H) (p:Fin 2):
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let μ:=canonicalTags h 1
    let b4:=fun l t=>centroid (μ n l) t
    let b:=fun j=>b4 (tag p j)
    let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t) (fun l=>b4 l t) (pair p) (tag p i)
    let G:=CanonicalPairCompanionMaterialC1.gradient (Scales.Gamma q L n) strength (μ n) (pair p)
    let A:=SourceCompanionNormWindow.spatial (d/4) b G
    let M:=SourceCompanionNormWindow.material (d/4) b v G
    let J:=SourceCompanionNormWindow.hessian (d/4) b G
    IntervalIntegrable A volume sout (sout+τ*S) ∧ IntervalIntegrable M volume sout (sout+τ*S) ∧
    IntervalIntegrable J volume sout (sout+τ*S) ∧ IntervalIntegrable (fun t=>(J t)^2) volume sout (sout+τ*S) ∧
    (∫t in sout..sout+τ*S,A t)≤160/(C.c₀^3*C.Kout^2) ∧
    τ*(∫t in sout..sout+τ*S,M t)≤512/(C.c₀^4*C.Kout^3)+4096/(C.c₀^3*C.Kout^2)+16384*(τ*Scales.h L^Scales.beta q)/(C.c₀^2*C.Kout) ∧
    d*(∫t in sout..sout+τ*S,J t)≤1280/(C.c₀^4*C.Kout^3) ∧
    τ*d^2*(∫t in sout..sout+τ*S,(J t)^2)≤14745600/(7*C.c₀^8*C.Kout^7):=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  rcases hg.2.1 with ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,hc0,_,_⟩
  let μ:=canonicalTags h 1
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b4:=fun l t=>centroid (μ n l) t
  let b:=fun j=>b4 (tag p j)
  let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t) (fun l=>b4 l t) (pair p) (tag p i)
  let G:=CanonicalPairCompanionMaterialC1.gradient (Scales.Gamma q L n) strength (μ n) (pair p)
  let ell:=fun t=>‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
  have he:sout∈Icc (0:ℝ) H:=
    (BootstrapSectionTimes.section_mem (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      hg.1.1 (tags h) (N-n)).2 sout (by simpa only [BootstrapSectionTimes.outgoing,if_pos hn] using hout)
  have hTime {t:ℝ} (ht:t∈Ioo sout (sout+τ*S)):t∈Ioo sout H:=⟨ht.1,ht.2.trans_le hEnd⟩
  have hTimeH {t:ℝ} (ht:t∈Ioo sout (sout+τ*S)):t∈Icc (0:ℝ) H:=⟨he.1.trans ht.1.le,(hTime ht).2.le⟩
  have hu:=on_unit h h3 1
  have hb (t:ℝ) (ht:t∈Ioo sout (sout+τ*S)) (l:Fin 4):b4 l t=BootstrapFinitePair.centers h 1 n t l:=
    integral_congr_ae (((hu.2.2 n l).2.2 t ⟨(hTimeH ht).1,(hTimeH ht).2.trans hg.1.2⟩).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  obtain ⟨D,hD,hG,hbc,hvc,hTube⟩:=SourceNativeCompanionNorms.local_data ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn hout p
  have hc:=SourceCanonicalCompanionSharp.separation_controls ⟨h3,hv,turn,hm,hg,hcmp⟩ hn hout hEnd
  have hMain:=SourceCompanionNormWindow.physical_costs (Scales.Gamma_pos q L n) (Scales.d_pos q L n)
    (by rfl:τ=d^2/Scales.Gamma q L n) hS hK hc0 (by norm_num:(0:ℝ)<3/4)
    (Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)).le ell hc.1 hc.2 b v
    (fun j=>(hbc j).mono (fun _ ht=>hTime ht)) (fun i=>(hvc i).mono (fun _ ht=>hTime ht)) G
    hD hG (fun t ht j x hx=>hTube t (hTime ht) j x hx) (by
      intro t ht i j x hx
      have hx':x∈Metric.closedBall (BootstrapFinitePair.centers h 1 n t (tag p j)) (Scales.d q L n/4):=by
        change x∈Metric.closedBall (b4 (tag p j) t) (Scales.d q L n/4) at hx
        rwa [hb t ht (tag p j)] at hx
      have hSp:=SourceCanonicalCompanionSharp.on_regime ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn (hTimeH ht) ht.1.le hout p j x hx'
      have hM:=SourceNativeCompanionMaterial.at_time ⟨h3,hv,turn,hm,hg,hcmp⟩ hL hScale hδ hcone hn (hTime ht) hout p i j x hx'
      refine ⟨hSp.2.2.2.1,?_,hSp.2.2.2.2⟩
      simpa only [G,v,b4,μ,ell,show (6144/(3/4):ℝ)=8192 by norm_num] using hM.2.2)
  dsimp only at hMain ⊢
  refine ⟨hMain.1,hMain.2.1,hMain.2.2.1,hMain.2.2.2.1,hMain.2.2.2.2.1,?_,hMain.2.2.2.2.2.2.1,hMain.2.2.2.2.2.2.2⟩
  exact hMain.2.2.2.2.2.1.trans_eq (by field_simp [hc0.ne',hK.ne'];ring)

/-- Exact source open-ball norms, finite before any real conversion. -/
theorem norms_at_time {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (ht:t∈Ioo sout H) (p:Fin 2):
    let d:=Scales.d q L n
    let μ:=canonicalTags h 1
    let b4:=fun l t=>centroid (μ n l) t
    let b:=fun j=>b4 (tag p j)
    let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t) (fun l=>b4 l t) (pair p) (tag p i)
    let G:=CanonicalPairCompanionMaterialC1.gradient (Scales.Gamma q L n) strength (μ n) (pair p)
    let U:=SourceExteriorNormIdentification.neighborhood (d/4) b t
    eLpNorm (fun x=>G (t,x)) ⊤ ((volume:Measure Plane).restrict U)=ENNReal.ofReal (SourceCompanionNormWindow.spatial (d/4) b G t) ∧
    Finset.univ.sup (fun i:Fin 2=>eLpNorm (fun x=>fderiv ℝ G (t,x) (1,v i t)) ⊤ ((volume:Measure Plane).restrict U))=
      ENNReal.ofReal (SourceCompanionNormWindow.material (d/4) b v G t) ∧
    eLpNorm (fun x=>fderiv ℝ (fun y=>G (t,y)) x) ⊤ ((volume:Measure Plane).restrict U)=
      ENNReal.ofReal (SourceCompanionNormWindow.hessian (d/4) b G t):=by
  obtain ⟨D,hD,hG,hb,hv,hTube⟩:=SourceNativeCompanionNorms.local_data hreg hδ hcone hn hout p
  exact SourceCompanionNormWindow.literal_norms (div_pos (Scales.d_pos q L n) (by norm_num))
    (fun j t=>centroid (canonicalTags h 1 n (tag p j)) t)
    (fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>canonicalTags h 1 k l t)
      (fun l=>centroid (canonicalTags h 1 n l) t) (pair p) (tag p i))
    (CanonicalPairCompanionMaterialC1.gradient (Scales.Gamma q L n) strength (canonicalTags h 1 n) (pair p))
    hD hG (hTube t ht)

end EulerLean.Patch.SourceNativeCompanionCosts
