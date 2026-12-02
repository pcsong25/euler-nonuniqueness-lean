import EulerLean.Patch.BootstrapDonorMaterial
import EulerLean.Patch.Lemma53
import EulerLean.Patch.HierarchyOutgoingPairTensorMomentC1

/-! The full signed donor tensor from (5.8). Its center is the genuine
exterior trajectory from the measured outgoing time. The reference uses
the one turn retained by the common regime at the incoming section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorTensor
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapOutgoingPairEntry SourceNormalizationJetsC1
open HierarchyOutgoingPairTensorMomentHelper SignedMoment
open scoped ENNReal

private theorem sum_of_max {a b c:ℝ} (hh:max a b≤c) : a+b≤2*c :=
  (add_le_add ((le_max_left _ _).trans hh) ((le_max_right _ _).trans hh)).trans_eq (two_mul c).symm

theorem exists_bound {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ A≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ}, (hg:Regime C B r h H) → n≤N →
      outgoing q L N n H C.hStar C.Rout (tags h)=some tin → 0≤S → tin+tau q L n*S≤H →
      let turn:=hg.2.2.choose n
      let u:=normalizedShift r
      let θ:=turn*r.baseDirection
      let ζ:=discrepancy (centered h 1 n tin) (RotationNormalization.rotateConfiguration turn (r.config r.Ta))
      ∀σ∈Icc (0:ℝ) S, NormalizedExteriorTensorData 1 q L C.δloc n (h.evolution 1).vorticity
        (canonicalTags h 1) tin C.Kout A (ζ+(eta q L n)^2) (HierarchyRemoteClockCapsC1.clockCap q L n) σ u θ := by
  obtain ⟨CD,hD,CG,hG,hCompare⟩:=BootstrapOutgoingPairComparison.exists_comparison h3 C hC hK hArc hcone
  have hpair:0<C.Cpair:=hC.2.2.2.2.2.2.2.2.2.2.1
  let A:=(6*C.Kout+10)*(2*CG)+2*(4*C.Cpair)
  refine ⟨A,by dsimp only [A]; nlinarith only [hK,hG,hpair,mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hG)],?_⟩
  filter_upwards [hCompare,BootstrapDonorMaterial.eventually_all_four h3 C hC (Rcore:=1) zero_lt_one]
    with L hComp hFour
  intro N n hq B r h H tin S hg hn hout hS hend
  let turn:=hg.2.2.choose n
  let θ:=turn*r.baseDirection
  let u:=normalizedShift r
  let z:=SourceArcCenteredReference.reference θ u
  let ζ:=measured h n tin (z 0)
  have hz:ζ=discrepancy (centered h 1 n tin) (RotationNormalization.rotateConfiguration turn (r.config r.Ta)):=by
    rw [show ζ=measured h n tin (z 0) from rfl,measured_eq hg hn hout]
    simp only [z,θ,u,reference_eq,add_zero]
  have hζ:0≤ζ:=by dsimp only [ζ,measured]; exact (norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hu:=normalized_shift hg.2.1 hK
  have hBounds:=(Lemma53.estimate (hComp hg hn hout hS hend hu θ)).2
  have hAll:=hFour hg hn hout hS hend
  let τ:=tau q L n
  let dₙ:=d q L n
  let Md:=HierarchyRemoteClockCapsC1.clockCap q L n
  let E:=ζ+(eta q L n)^2
  have hM:0≤Md:=by dsimp only [Md,HierarchyRemoteClockCapsC1.clockCap]; positivity [tau_pos q L n,h_pos L]
  have hE:(eta q L n)^2≤E:=le_add_of_nonneg_left hζ
  dsimp only
  intro σ hσ
  let t:=time tin τ σ
  let ν:=SourceNormalizationExteriorC1.components tin τ dₙ (canonicalTags h 1 n)
  let b:=dₙ⁻¹ • CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity
    (Gamma q L n) (canonicalTags h 1 n) tin t
  have hτ:=tau_pos q L n
  have ht:t∈Icc (0:ℝ) H:=⟨add_nonneg (BootstrapOutgoingPairGeometry.entry_mem hg hn hout).1 (mul_nonneg hτ.le hσ.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hσ.2 hτ.le) tin).trans hend⟩
  have hNorm (i:Fin 4):=by
    obtain ⟨hp,hpos,hmass,_⟩:=BootstrapArcMaterial.probability_at hg 1 ht n i
    exact SourceProbabilityMoments.probability (d_pos q L n) (hp 1) (hp ⊤) hpos hmass
      (BootstrapChartMaterial.macro_carrier hg 1 ht hn i)
  have hgσ:=BootstrapOutgoingPairGeometry.at_time hg hArc hcone hK hn hout hσ.1 ht.2
  have hv:=sum_of_max (hBounds σ hσ).1
  have hm:=sum_of_max (hBounds σ hσ).2
  obtain ⟨ha,hjet,hA,hV,hU,hc,hR,_⟩:=hu
  have hh:=SelectedAdjacentTensorMomentHelper.adjacent_tensor_at hAll hσ hK (Cstar:=2*CG) (by linarith)
    (by positivity) hM hE (fun i=>(hNorm i).2.1) (fun i=>(hNorm i).2.2.1)
    (fun i=>(hNorm i).2.2.2.1) (fun i=>(hNorm i).2.2.2.2) b (1:ℝ) u ha hjet
    hA hV hU hc hR θ hgσ.2.1.2 hgσ.2.2.1.2
    (hv.trans_eq (by change 2*(CG*(E+Md*σ))=(2*CG)*(E+Md*σ);ring))
    (hm.trans_eq (by change 2*(CG*(E*(1+σ)+Md*(σ+σ^2)))=(2*CG)*(E*(1+σ)+Md*(σ+σ^2));ring))
  change NormalizedExteriorTensorData 1 q L C.δloc n _ _ tin C.Kout A _ _ σ u θ
  change NormalizedExteriorTensorData 1 q L C.δloc n _ _ tin C.Kout A
    (discrepancy (centered h 1 n tin) (RotationNormalization.rotateConfiguration turn (r.config r.Ta))+
      (eta q L n)^2) _ σ u θ
  rw [←hz]
  refine ⟨hNorm,hh.2.1,?_,?_,?_,?_⟩
  · simpa only [one_mul,one_smul,abs_one] using hh.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hh.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hh.2.2.2.2.1
  · simpa only [one_mul,one_smul,abs_one] using hh.2.2.2.2.2.1

/-- Paying the normalized tensor error on the actual receiver clock
preserves both the linear and the quadratic elapsed terms in (5.8). -/
theorem receiver_payment {q L A E K δ tin σ:ℝ} {k:ℕ} {Ω:ℝ→Plane→ℝ}
    {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {u:ℝ→VortexState} {turn:Circle}
    (hA:0≤A) (hσ:0≤σ)
    (hh:NormalizedExteriorTensorData 1 q L δ (k+1) Ω μ tin K A E
      (HierarchyRemoteClockCapsC1.clockCap q L (k+1)) σ u turn) :
    let n:=k+1
    let ηr:=timeRatio q L k
    let s:=ηr*σ
    let ν:=SourceNormalizationExteriorC1.components tin (tau q L n) (d q L n) (μ n)
    let b:=(d q L n)⁻¹ • CanonicalClusterExteriorReferenceC1.reference 1 Ω
      (Gamma q L n) (μ n) tin (time tin (tau q L n) σ)
    let ω:=ClusterEnergy.vorticity strength (fun i=>ν i σ)
    let M:=∫x:Plane,ω x • tensor (x-b) (x-b)
    let z:=SourceArcCenteredReference.reference turn u σ
    ηr*‖M-secondMoment z‖≤A*(E*(ηr+s)+320*(tau q L k*Scales.h L^beta q)*(ηr*s+s^2)) :=
  (mul_le_mul_of_nonneg_left hh.2.2.2.2.2 (timeRatio_pos q L k).le).trans
    (SelectedAdjacentSignedMomentHelper.hierarchy_receiver_clock_payment q L k hσ rfl hA).2.2

end EulerLean.Patch.BootstrapDonorTensor
