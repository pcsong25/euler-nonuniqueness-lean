import EulerLean.Patch.SourceSharpCompanionCrossCenter
import EulerLean.Patch.SourceCanonicalCompanionSharp

/-! True native companion cross-center and averaged-field control. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNativeCompanionCrossCenter
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 SourceCanonicalCompanionSharp
open scoped ENNReal Topology

private theorem field_eq (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (t:ℝ) (p:Fin 2):
    CanonicalPairCompanionMaterialC1.field Γ strength μ (pair p) t=
      SourceNeutralCompanionSharp.field Γ (fun i=>μ (tag (1-p) i) t):=by
  have h0:(Finset.univ\({0,2}:Finset (Fin 4)))={1,3}:=by decide
  have h1:(Finset.univ\({1,3}:Finset (Fin 4)))={0,2}:=by decide
  funext x
  fin_cases p <;> simp [pair,tag,CanonicalPairCompanionMaterialC1.field,SourceNeutralCompanionSharp.field,h0,h1,strength,sub_eq_add_neg]

/-- No cross-center or averaged-field estimate is supplied: true canonical
probabilities and the native pair geometry derive both, at CLOSED times. -/
theorem on_regime {q L:ℝ} {N:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H:ℝ} (hreg:Regime C B r h H)
    (hδ:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) {n:ℕ} (hn:n≤N) {sout t:ℝ}
    (ht:t∈Icc (0:ℝ) H) (hst:sout≤t)
    (hout:BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h)=some sout) (p:Fin 2):
    let Γ:=Scales.Gamma q L n
    let d:=Scales.d q L n
    let ell:=‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖
    let μ:=canonicalTags h 1 n
    let b:=fun j=>centroid (μ (tag p j)) t
    let F:=CanonicalPairCompanionMaterialC1.field Γ strength μ (pair p) t
    ‖F (b 0)-F (b 1)‖≤(320*Γ*d/ell^3)*‖b 0-b 1‖ ∧
    ‖F (b 0)-F (b 1)‖/‖b 0-b 1‖≤320*Γ*d/ell^3 ∧
    (∀i:Fin 2,Integrable (fun x=>μ (tag p i) t x • F x) volume) ∧
    ‖(∫x,μ (tag p 0) t x • F x)-(∫x,μ (tag p 1) t x • F x)‖≤800*Γ*d^2/ell^3:=by
  have h3:=hreg.1
  obtain ⟨_,hv,turn,hm,hg,hcmp⟩:=hreg
  let μ:=canonicalTags h 1 n
  let d:=Scales.d q L n
  have hd:0<d:=Scales.d_pos q L n
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.1.2⟩
  have hu:=on_unit h h3 1
  have hb (l:Fin 4):centroid (μ l) t=BootstrapFinitePair.centers h 1 n t l:=
    integral_congr_ae (((hu.2.2 n l).2.2 t ht1).mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hGeom:=pair_geometry ⟨h3,hv,turn,hm,hg,hcmp⟩ hδ hcone hn ht hst hout
  have hp (i:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    (hu.1.inverse_at t ht1) ((hu.2.2 n i).1 t ht1)
    (memLp_one_iff_integrable.mp ((disk_properties h 1 n i).1 1)) (Eventually.of_forall (disk_properties h 1 n i).2.1)
  have hTop (i:Fin 4):MemLp (μ i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hu.1 (hu.2.2 n i).1
      ((disk_properties h 1 n i).1 ⊤) t ht1).1
  have hMass (i:Fin 4):(∫x,μ i t x)=1:=(hp i).2.2.trans (disk_properties h 1 n i).2.2.1
  have hCar (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid (μ i) t) (d/4)→μ i t x=0:=by
    rw [hb i]
    apply vanishes_off h3 1 n i ht1
    apply (hGeom.core i).trans
    apply Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall _)
    linarith only [hGeom.receiving,mul_nonneg hGeom.radius_pos.le hd.le]
  have hLen (k:Fin 2):‖centroid (μ (tag k 0)) t-centroid (μ (tag k 1)) t‖≤2*d:=by
    rw [hb,hb]
    fin_cases k
    · exact hGeom.first.2
    · exact hGeom.second.2
  have hMid:‖GeneralPairs.q (BootstrapFinitePair.centers h 1 n t)‖≤
      ‖(centroid (μ (tag p 0)) t+centroid (μ (tag p 1)) t)/2-
        (centroid (μ (tag (1-p) 0)) t+centroid (μ (tag (1-p) 1)) t)/2‖:=by
    simp_rw [hb]
    fin_cases p
    · exact le_rfl
    · rw [norm_sub_rev];exact le_rfl
  have hMain:=SourceSharpCompanionCrossCenter.on_probabilities (Scales.Gamma_pos q L n).le hd hGeom.separation
    (fun i=>μ (tag p i) t) (fun i=>μ (tag (1-p) i) t)
    (fun i=>(hp _).1) (fun i=>hTop _) (fun i=>(hp _).2.1) (fun i=>hMass _)
    (fun i=>(hp _).1) (fun i=>(hp _).2.1) (fun i=>hMass _)
    (fun i=>hCar _) (fun i=>hCar _) (hLen p) (hLen (1-p)) hMid
  dsimp only
  rw [field_eq]
  exact hMain

end EulerLean.Patch.SourceNativeCompanionCrossCenter
