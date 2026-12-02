import EulerLean.Patch.BootstrapOutgoingPairRemote

/-! The physical exterior trajectory is anchored at the literal mean of
the four outgoing centroids. In particular the finest initial section has
zero comparison error under its prescribed rotation, also for cutoff zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingPairEntry
open Set MeasureTheory Euler Vortex ConfigurationField Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry Definition41 BootstrapSectionTimes SourceNormalizationJetsC1

variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}

def discrepancy (y z:Configuration) : ℝ :=
  max (max ‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖ ‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)
    (max ‖GeneralPairs.m₁ y-GeneralPairs.m₁ z‖ ‖GeneralPairs.m₂ y-GeneralPairs.m₂ z‖)

def measured (h:Pair q L N hq) (n:ℕ) (tin:ℝ) (z:Configuration) : ℝ :=
  let dₙ:=d q L n
  let μ:=canonicalTags h 1 n
  let ν:=SourceNormalizationExteriorC1.components tin (tau q L n) dₙ μ
  let y:=fun i=>TransportMoment.centroid (ν i) 0
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin tin
  max (max ‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖ ‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)
    (max ‖GeneralPairs.m₁ y-dₙ⁻¹ • c-GeneralPairs.m₁ z‖ ‖GeneralPairs.m₂ y-dₙ⁻¹ • c-GeneralPairs.m₂ z‖)

theorem centered_at_entry (hg:Regime C B r h H) (hn:n≤N) {tin:ℝ}
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tin) :
    let dₙ:=d q L n
    let μ:=canonicalTags h 1 n
    let ν:=SourceNormalizationExteriorC1.components tin (tau q L n) dₙ μ
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin tin
    (fun i=>TransportMoment.centroid (ν i) 0-dₙ⁻¹ • c)=centered h 1 n tin := by
  let μ:=canonicalTags h 1 n
  let b:=BootstrapFinitePair.centers h 1 n tin
  have ht:=BootstrapOutgoingPairGeometry.entry_mem hg hn hout
  have hb (i:Fin 4):TransportMoment.centroid (μ i) tin=b i:=
    integral_congr_ae ((BootstrapArcMaterial.probability_at hg 1 ht n i).2.2.2.mono
      fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  have hm:SourceMeanCenter.center μ tin=SourceRigidResidual.mean b:=by
    change SourceMeanCenter.mean (fun i=>TransportMoment.centroid (μ i)) tin=_
    simp only [SourceMeanCenter.mean,SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,
      Fintype.card_fin,Nat.cast_ofNat,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,hb]
    exact inv_mul_eq_div _ _
  have hc:=(BootstrapOutgoingPairRemote.exterior_path hg hn hout).1
  have hy (i:Fin 4):TransportMoment.centroid
      (SourceNormalizationExteriorC1.components tin (tau q L n) (d q L n) μ i) 0=(d q L n)⁻¹ • b i:=by
    simp only [TransportMoment.centroid,SourceNormalizationExteriorC1.components,time,mul_zero,add_zero]
    exact (BootstrapArcMaterial.scaling hg 1 ht hn i).2.1.trans (congrArg ((d q L n)⁻¹ • ·) (hb i))
  dsimp only
  funext i
  rw [hy i,hc,hm]
  exact (smul_sub _ (b i) (SourceRigidResidual.mean b)).symm

theorem measured_eq (hg:Regime C B r h H) (hn:n≤N) {tin:ℝ}
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tin) (z:Configuration) :
    measured h n tin z=discrepancy (centered h 1 n tin) z := by
  rw [←centered_at_entry hg hn hout]
  let μ:=canonicalTags h 1 n
  let ν:=SourceNormalizationExteriorC1.components tin (tau q L n) (d q L n) μ
  let y:=fun i=>TransportMoment.centroid (ν i) 0
  let p:=(d q L n)⁻¹ • CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity
    (Gamma q L n) μ tin tin
  have hv (i j:Fin 4):(y i-p)-(y j-p)=y i-y j:=by abel
  have hm (i j:Fin 4):((y i-p)+(y j-p))/2=(y i+y j)/2-p:=by ring
  change max (max ‖GeneralPairs.d₁ y-GeneralPairs.d₁ z‖ ‖GeneralPairs.d₂ y-GeneralPairs.d₂ z‖)
    (max ‖GeneralPairs.m₁ y-p-GeneralPairs.m₁ z‖ ‖GeneralPairs.m₂ y-p-GeneralPairs.m₂ z‖)=
      discrepancy (fun i=>y i-p) z
  simp only [discrepancy,GeneralPairs.d₁,GeneralPairs.d₂,GeneralPairs.m₁,GeneralPairs.m₂,hv,hm]

theorem top_zero (hg:Regime C B r h H) {turn:ℕ→Circle} (hm:Matched C r h H turn) :
    measured h N 0 (RotationNormalization.rotateConfiguration (turn N) (r.config r.Ta))=0 := by
  have htop:outgoing q L N N H C.hStar C.Rout (tags h)=some 0:=(top_pair N (tags h) (le_rfl:(0:ℝ)≤0)).2.1
  rw [measured_eq hg le_rfl htop,hm.1]
  simp [discrepancy]

end EulerLean.Patch.BootstrapOutgoingPairEntry
