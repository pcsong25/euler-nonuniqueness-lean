import EulerLean.Patch.BootstrapScatteringDirection
import EulerLean.Patch.BootstrapDonorTensor
import EulerLean.Patch.BootstrapAdjacentGrowth

/-! The actual material donor tensor and midpoint comparison for one
specified direction throughout the outgoing stage. Both estimates use
the discrepancy measured at entry against that very same section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDirectionalDonor
open Set Filter MeasureTheory Euler Vortex ConfigurationField GeneralPairs Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapScatteringDirection SourceNormalizationJetsC1
open HierarchyOutgoingPairTensorMomentHelper
open private sum_of_max from EulerLean.Patch.BootstrapDonorTensor
open scoped ENNReal

def Stage {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (C:Constants) (r:Reference)
    (n:ℕ) (tin S G A:ℝ) (e:Circle) : Prop :=
  let Z:=SourceArcCenteredReference.reference e (normalizedShift r)
  let E:=error h r n tin e+(eta q L n)^2
  let M:=HierarchyRemoteClockCapsC1.clockCap q L n
  let dₙ:=d q L n
  let τ:=tau q L n
  let μ:=canonicalTags h 1 n
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin
  (eta q L n)^2≤E ∧ E≤1 ∧ G*(E+M*S)≤1/8 ∧ ∀v∈Icc (0:ℝ) S,
    let y:=fun i=>center (SourceNormalizationExteriorC1.components tin τ dₙ μ i v)
    let b:=dₙ⁻¹ • c (time tin τ v)
    NormalizedExteriorTensorData 1 q L C.δloc n (h.evolution 1).vorticity
      (canonicalTags h 1) tin C.Kout A E M v (normalizedShift r) e ∧
      ‖m₁ y-b-m₁ (Z v)‖+‖m₂ y-b-m₂ (Z v)‖≤G*(E*(1+v)+M*(v+v^2)) ∧
      ‖SourceRigidResidual.mean y-b‖≤(1+v)/16 ∧ ‖GeneralPairs.q y‖≤7*(C.Kout+v)

theorem exists_constants {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃G≥(1:ℝ),∃A≥(1:ℝ),∃ζ₀>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ},Regime C B r h H → n≤N →
      outgoing q L N n H C.hStar C.Rout (tags h)=some tin → 0≤S → tin+tau q L n*S≤H →
      ∀e:Circle,error h r n tin e≤ζ₀ → Stage h C r n tin S G A e := by
  obtain ⟨_,_,CG,hG,hcomp⟩:=BootstrapOutgoingPairComparison.exists_comparison h3 C hC hK hArc hcone
  let G:=2*CG
  have hG':1≤G:=by dsimp only [G];linarith only [hG]
  have hGp:0<G:=zero_lt_one.trans_le hG'
  have hpair:0<C.Cpair:=hC.2.2.2.2.2.2.2.2.2.2.1
  let A:=(6*C.Kout+10)*G+2*(4*C.Cpair)
  have hA:1≤A:=by dsimp only [A];nlinarith only [hK,hG',hpair,mul_nonneg (sub_nonneg.mpr hK) hGp.le]
  obtain ⟨hz,_,T,_,_,hT⟩:=OutgoingPairGrowthGuardSmall.exists_threshold h3 (show 1≤2*G by linarith) 0
  let ζ₀:=OutgoingPairGrowthGuardSmall.allowance (2*G)
  refine ⟨G,hG',A,hA,ζ₀,hz,?_⟩
  filter_upwards [hcomp,eventually_ge_atTop T,BootstrapDonorMaterial.eventually_all_four h3 C hC
    (Rcore:=1) zero_lt_one] with L hcomp hlarge hfour
  intro N n hq B r h H tin S hg hn hout hS hend e herr
  let u:=normalizedShift r
  let Z:=SourceArcCenteredReference.reference e u
  let ζ:=error h r n tin e
  let E:=ζ+(eta q L n)^2
  let M:=HierarchyRemoteClockCapsC1.clockCap q L n
  have hζ:0≤ζ:=(norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE:(eta q L n)^2≤E:=le_add_of_nonneg_left hζ
  have ht0:=BootstrapOutgoingPairGeometry.entry_mem hg hn hout
  have hclock:=HierarchyRemoteClockCapsC1.stage_duration ht0.1 hS hend hg.2.2.choose_spec.2.1.1.2
  have hM:0<M:=hclock.1
  have hsm:=hT L hlarge
  have hpay:G*(E+M*S)≤1/8:=by
    calc
      _ ≤ G*(ζ₀+ζ₀+ζ₀) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add herr (hsm.1 n).le)
        (hclock.2.1.trans hsm.2.1)) hGp.le
      _ = 3/32 := by dsimp only [ζ₀,OutgoingPairGrowthGuardSmall.allowance];field_simp;norm_num
      _ ≤ _ := by norm_num
  have hE0:0≤E:=(sq_nonneg _).trans hE
  have hE1:E≤1:=by nlinarith only [hpay,mul_nonneg (sub_nonneg.mpr hG') hE0,mul_nonneg (mul_nonneg hGp.le hM.le) hS]
  have hu:=normalized_shift hg.2.1 hK
  have hest:=(Lemma53.estimate (hcomp hg hn hout hS hend hu e)).2
  have hentry:BootstrapOutgoingPairEntry.measured h n tin (Z 0)=ζ:=BootstrapOutgoingPairEntry.measured_eq hg hn hout _
  obtain ⟨ha,hjet,hact,hst,hu0,hc0,hR,_⟩:=hu
  have href:=SourceOutgoingReferenceNorms.bounds ha hK (fun t ht=>(hjet t ht).2) (fun t ht=>(hjet t ht).1)
    hact hst hu0 hc0 hR e
  refine ⟨hE,hE1,hpay,?_⟩
  intro v hv
  let τ:=tau q L n
  let dₙ:=d q L n
  let t:=time tin τ v
  let μ:=canonicalTags h 1 n
  let ν:=SourceNormalizationExteriorC1.components tin τ dₙ μ
  let y:=fun i=>center (ν i v)
  let b:=dₙ⁻¹ • CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin t
  let m:=‖m₁ y-b-m₁ (Z v)‖+‖m₂ y-b-m₂ (Z v)‖
  have ht:t∈Icc (0:ℝ) H:=⟨add_nonneg ht0.1 (mul_nonneg (tau_pos q L n).le hv.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 (tau_pos q L n).le) tin).trans hend⟩
  have hNorm (i:Fin 4):=by
    obtain ⟨hp,hpos,hmass,_⟩:=BootstrapArcMaterial.probability_at hg 1 ht n i
    exact SourceProbabilityMoments.probability (d_pos q L n) (hp 1) (hp ⊤) hpos hmass
      (BootstrapChartMaterial.macro_carrier hg 1 ht hn i)
  have hshape:=BootstrapOutgoingPairGeometry.at_time hg hArc hcone hK hn hout hv.1 ht.2
  have hvectors:=sum_of_max (hest v hv).1
  have hmid:=sum_of_max (hest v hv).2
  change _≤2*(CG*(BootstrapOutgoingPairEntry.measured h n tin (Z 0)+(eta q L n)^2+M*v)) at hvectors
  change m≤2*(CG*((BootstrapOutgoingPairEntry.measured h n tin (Z 0)+(eta q L n)^2)*(1+v)+M*(v+v^2))) at hmid
  rw [hentry] at hvectors hmid
  have hm:m≤G*(E*(1+v)+M*(v+v^2)):=hmid.trans_eq (by dsimp only [E,G];ring)
  have htensor:=SelectedAdjacentTensorMomentHelper.adjacent_tensor_at (hfour hg hn hout hS hend) hv hK
    (Cstar:=G) hG' (by positivity) hM.le hE (fun i=>(hNorm i).2.1) (fun i=>(hNorm i).2.2.1)
    (fun i=>(hNorm i).2.2.2.1) (fun i=>(hNorm i).2.2.2.2) b (1:ℝ) u ha hjet hact hst hu0 hc0 hR e
    hshape.2.1.2 hshape.2.2.1.2 (hvectors.trans_eq (by dsimp only [E,G];ring)) hm
  have hsmall:m≤(1+v)/8:=by
    calc
      _ ≤ G*(E*(1+v)+M*(v+v^2)) := hm
      _ = (1+v)*(G*(E+M*v)) := by ring
      _ ≤ (1+v)*(1/8) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 hM.le) E) hGp.le).trans hpay) (by linarith only [hv.1])
      _ = _ := by ring
  have hmean:=(ActualExteriorMeanDisplacement.reference_mean_displacement y b e
    (hjet v (ha.trans_le hv.1)).2 (hjet v (ha.trans_le hv.1)).1).2.2.1
  have heq:GeneralPairs.q y-GeneralPairs.q (Z v)=(m₁ y-b-m₁ (Z v))-(m₂ y-b-m₂ (Z v)):=by
    dsimp only [GeneralPairs.q];abel
  have hsep:=norm_le_norm_sub_add (GeneralPairs.q y) (GeneralPairs.q (Z v))
  rw [heq] at hsep
  have hqref:‖GeneralPairs.q (Z v)‖≤6*(C.Kout+v):=(href v hv.1).2.2.2
  have hdif:‖(m₁ y-b-m₁ (Z v))-(m₂ y-b-m₂ (Z v))‖≤m:=norm_sub_le _ _
  refine ⟨⟨hNorm,htensor.2.1,?_,?_,?_,?_⟩,hm,
    (hmean.trans (div_le_div_of_nonneg_right hsmall (by norm_num))).trans_eq (by ring),?_⟩
  · simpa only [one_mul,one_smul,abs_one] using htensor.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using htensor.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using htensor.2.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using htensor.2.2.2.2.2.1
  · change ‖GeneralPairs.q y‖≤7*(C.Kout+v)
    linarith only [hsep,hdif,hsmall,hqref,hK,hv.1]

end EulerLean.Patch.BootstrapDirectionalDonor
