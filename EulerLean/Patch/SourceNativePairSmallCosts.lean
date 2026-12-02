import EulerLean.Patch.SourceNativePairCosts
import EulerLean.Scales.NativeCompanionCostMargins

/-! One original scale pays the four actual native pair exterior costs. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativePairSmallCosts
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

def spatial {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (p:Fin 2) (t:ℝ):ℝ:=
  let μ:=canonicalTags h 1
  let b:=fun j t=>centroid (μ n (tag p j)) t
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
  max (SourceCompanionNormWindow.spatial (Scales.d q L n/8) b
    (fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2) t) (NeutralPairSourceNorms.crossRatio b F t)

def material {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (p:Fin 2) (t:ℝ):ℝ:=
  let μ:=canonicalTags h 1
  let b4:=fun l t=>centroid (μ n l) t
  let b:=fun j=>b4 (tag p j)
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
  let v:=fun i t=>FrozenComponentVelocity.physical q L N n strength (fun k l=>μ k l t)
    (fun l=>b4 l t) (pair p) (tag p i)
  SourceCompanionNormWindow.material (Scales.d q L n/8) b v (fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2) t

def hessian {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (p:Fin 2) (t:ℝ):ℝ:=
  let μ:=canonicalTags h 1
  let b:=fun j t=>centroid (μ n (tag p j)) t
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) strength (μ n) (h.evolution 1).vorticity (pair p)
  SourceCompanionNormWindow.hessian (Scales.d q L n/8) b (fun z:ℝ×Plane=>fderiv ℝ (F z.1) z.2) t

def cost {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (p:Fin 2) (sout S:ℝ):ℝ:=
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  (∫t in sout..sout+τ*S,spatial h n p t)+τ*(∫t in sout..sout+τ*S,material h n p t)+
    d*(∫t in sout..sout+τ*S,hessian h n p t)+τ*d^2*(∫t in sout..sout+τ*S,(hessian h n p t)^2)

theorem on_window {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hcs:C.cstar=1/8) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout S:ℝ}
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout)
    (hS:0≤S) (hEnd:sout+Scales.tau q L n*S≤H)
    (hMargin:Scales.d q L n/2≤C.δloc*Scales.R L n) (p:Fin 2):
    let τ:=Scales.tau q L n
    IntervalIntegrable (spatial h n p) volume sout (sout+τ*S) ∧
    IntervalIntegrable (material h n p) volume sout (sout+τ*S) ∧
    IntervalIntegrable (hessian h n p) volume sout (sout+τ*S) ∧
    IntervalIntegrable (fun t=>(hessian h n p t)^2) volume sout (sout+τ*S) ∧
    cost h n p sout S≤Scales.NativeCompanionCostMargins.price q L C.c₀ C.Kout n (τ*S):=by
  have hh:=SourceNativePairCosts.on_window hreg hcs hL hScale hδ hcone hn hout hS hEnd hMargin p
  dsimp only at hh
  rcases hh with ⟨hA,hM,hJ,hJ2,hAI,hMI,hJI,hJ2I⟩
  refine ⟨hA,hM,hJ,hJ2,?_⟩
  have hSum:=add_le_add (add_le_add (add_le_add hAI hMI) hJI) hJ2I
  exact hSum.trans_eq (by dsimp only [Scales.NativeCompanionCostMargins.price,Scales.NativeCompanionCostMargins.base];ring)

/-- After a fixed numerical K payment, one L works before every finite
cutoff, every actual native stopped history, both dipoles and every
closed physical prefix, including the singleton prefix. -/
theorem eventually_small {q ε:ℝ} (hq:3≤q) (C:Constants) (hC:C.positive)
    (hcs:C.cstar=1/8) (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hBase:Scales.NativeCompanionCostMargins.base C.c₀ C.Kout<ε):
    ∀ᶠL:ℝ in atTop,∀N:ℕ,∀(hq':1<q),∀(B:BootstrapRegimeComparison.Constants),
    ∀(r:Reference),∀(h:Pair q L N hq'),∀H:ℝ,Regime C B r h H→
    ∀n≤N,∀sout S:ℝ,BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout→
    0≤S→sout+Scales.tau q L n*S≤H→∀p:Fin 2,
    let τ:=Scales.tau q L n
    IntervalIntegrable (spatial h n p) volume sout (sout+τ*S) ∧
    IntervalIntegrable (material h n p) volume sout (sout+τ*S) ∧
    IntervalIntegrable (hessian h n p) volume sout (sout+τ*S) ∧
    IntervalIntegrable (fun t=>(hessian h n p t)^2) volume sout (sout+τ*S) ∧ cost h n p sout S<ε:=by
  rcases hC with ⟨hδloc,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,hc,_,_⟩
  filter_upwards [Scales.eventually_scale_admissible hq,
    SourceNativePairExterior.eventually_scale_margin hq hδloc,
    Scales.NativeCompanionCostMargins.eventually_price hq hc hK hBase] with L hL hMargin hPrice
  intro N hq' B r h H hreg n hn sout S hout hS hEnd p
  have he:=BootstrapOutgoingPairGeometry.entry_mem hreg hn hout
  have hg:=hreg.2.2.choose_spec.2.1
  have hDuration:Scales.tau q L n*S∈Icc (0:ℝ) 1:=
    ⟨mul_nonneg (Scales.tau_pos q L n).le hS,by linarith only [he.1,hEnd,hg.1.2]⟩
  have hh:=on_window hreg hcs hL.1 hL.2 hδ hcone hn hout hS hEnd (hMargin.2 n) p
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.trans_lt (hPrice.2 n _ hDuration)⟩

end EulerLean.Patch.SourceNativePairSmallCosts
