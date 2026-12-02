import EulerLean.Patch.BootstrapAdjacentReceiverMoment
import EulerLean.Vortex.SourceOutgoingReferenceNorms
import EulerLean.Vortex.ActualExteriorMeanDisplacement
import EulerLean.Scales.OutgoingPairGrowthGuardSmall

/-! Admissibility of the true measured outgoing error for the adjacent
Taylor expansion. The allowance is fixed before the scale and the cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentGrowth
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic GeneralPairs
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapOutgoingPairEntry SourceNormalizationJetsC1
open scoped ENNReal

def error {q L H:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
    {r:Reference} {h:Pair q L N hq} (hg:Regime C B r h H) (k:ℕ) (tin:ℝ) : ℝ :=
  discrepancy (centered h 1 k tin) (RotationNormalization.rotateConfiguration (hg.2.2.choose k) (r.config r.Ta))

def Control {q L H:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
    {r:Reference} {h:Pair q L N hq} (hg:Regime C B r h H) (k:ℕ) (tin S A:ℝ) : Prop :=
  let E:=error hg k tin+(eta q L k)^2
  let M:=HierarchyRemoteClockCapsC1.clockCap q L k
  let dₙ:=d q L k
  let τ:=tau q L k
  let μ:=canonicalTags h 1 k
  let ν:=SourceNormalizationExteriorC1.components tin τ dₙ μ
  let Z:=SourceArcCenteredReference.reference (hg.2.2.choose k*r.baseDirection) (normalizedShift r)
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L k) μ tin
  (eta q L k)^2≤E ∧ E≤1 ∧ A*(E+M*S)≤1/8 ∧ ∀v∈Icc (0:ℝ) S,
    let y:=fun i=>center (ν i v)
    let b:=dₙ⁻¹ • c (time tin τ v)
    ‖m₁ y-b-m₁ (Z v)‖+‖m₂ y-b-m₂ (Z v)‖≤A*(E*(1+v)+M*(v+v^2)) ∧
      ‖SourceRigidResidual.mean y-b‖≤(1+v)/16 ∧ ‖GeneralPairs.q y‖≤7*(C.Kout+v)

theorem exists_allowance {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ A≥(1:ℝ),∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ}, (hg:Regime C B r h H) → k≤N →
      outgoing q L N k H C.hStar C.Rout (tags h)=some tin → 0≤S → tin+tau q L k*S≤H →
      error hg k tin≤z₀ → Control hg k tin S A := by
  obtain ⟨CD,_,CG,hG,hcomp⟩:=BootstrapOutgoingPairComparison.exists_comparison h3 C hC hK hArc hcone
  let A:=2*CG
  have hA:1≤A:=by dsimp only [A];linarith
  have hAp:0<A:=zero_lt_one.trans_le hA
  obtain ⟨hz,_,T,_,_,hT⟩:=OutgoingPairGrowthGuardSmall.exists_threshold h3 (show 1≤2*A by linarith) 0
  let z₀:=OutgoingPairGrowthGuardSmall.allowance (2*A)
  refine ⟨A,hA,z₀,hz,?_⟩
  filter_upwards [hcomp,eventually_ge_atTop T] with L hcomp hlarge
  intro N k hq B r h H tin S hg hk hout hS hend herr
  let u:=normalizedShift r
  let turn:=hg.2.2.choose k*r.baseDirection
  let Z:=SourceArcCenteredReference.reference turn u
  let ζ:=error hg k tin
  let E:=ζ+(eta q L k)^2
  let M:=HierarchyRemoteClockCapsC1.clockCap q L k
  have hζ:0≤ζ:=(norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE:(eta q L k)^2≤E:=le_add_of_nonneg_left hζ
  have htin:=BootstrapOutgoingPairGeometry.entry_mem hg hk hout
  have hclock:=HierarchyRemoteClockCapsC1.stage_duration htin.1 hS hend hg.2.2.choose_spec.2.1.1.2
  have hM:0<M:=hclock.1
  have hsm:=hT L hlarge
  have hpay:A*(E+M*S)≤1/8:=by
    calc
      _ ≤ A*(z₀+z₀+z₀) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add herr (hsm.1 k).le)
        (hclock.2.1.trans hsm.2.1)) hAp.le
      _ = 3/32 := by dsimp only [z₀,OutgoingPairGrowthGuardSmall.allowance];field_simp;norm_num
      _ ≤ _ := by norm_num
  have hE0:0≤E:=(sq_nonneg _).trans hE
  have hEA:E≤1:=by nlinarith only [hpay,mul_nonneg (sub_nonneg.mpr hA) hE0,mul_nonneg (mul_nonneg hAp.le hM.le) hS]
  have hu:=normalized_shift hg.2.1 hK
  have hh:=(Lemma53.estimate (hcomp hg hk hout hS hend hu turn)).2
  have hmeas:measured h k tin (Z 0)=ζ:=by
    rw [measured_eq hg hk hout]
    simp only [Z,turn,u,reference_eq,add_zero,ζ,error]
  obtain ⟨ha,hjet,hact,hst,hu0,hc0,hR,_⟩:=hu
  have href:=SourceOutgoingReferenceNorms.bounds ha hK (fun t ht=>(hjet t ht).2) (fun t ht=>(hjet t ht).1)
    hact hst hu0 hc0 hR turn
  refine ⟨hE,hEA,hpay,?_⟩
  intro v hv
  let y:=fun i=>center (SourceNormalizationExteriorC1.components tin (tau q L k) (d q L k) (canonicalTags h 1 k) i v)
  let b:=(d q L k)⁻¹ • CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity
    (Gamma q L k) (canonicalTags h 1 k) tin (time tin (tau q L k) v)
  let m:=‖m₁ y-b-m₁ (Z v)‖+‖m₂ y-b-m₂ (Z v)‖
  have hmax:=(hh v hv).2
  change max ‖m₁ y-b-m₁ (Z v)‖ ‖m₂ y-b-m₂ (Z v)‖≤CG*((measured h k tin (Z 0)+(eta q L k)^2)*(1+v)+M*(v+v^2)) at hmax
  rw [hmeas] at hmax
  have hm:m≤A*(E*(1+v)+M*(v+v^2)):=
    (add_le_add ((le_max_left _ _).trans hmax) ((le_max_right _ _).trans hmax)).trans_eq (by dsimp only [E,A];ring)
  have hms:m≤(1+v)/8:=by
    have hw:0≤1+v:=add_nonneg zero_le_one hv.1
    calc
      _ ≤ A*(E*(1+v)+M*(v+v^2)) := hm
      _ = (1+v)*(A*(E+M*v)) := by ring
      _ ≤ (1+v)*(1/8) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 hM.le) E) hAp.le).trans hpay) hw
      _ = _ := by ring
  have hm0:=(ActualExteriorMeanDisplacement.reference_mean_displacement y b turn
    (hjet v (ha.trans_le hv.1)).2 (hjet v (ha.trans_le hv.1)).1).2.2.1
  have he:GeneralPairs.q y-GeneralPairs.q (Z v)=(m₁ y-b-m₁ (Z v))-(m₂ y-b-m₂ (Z v)):=by
    dsimp only [GeneralPairs.q];abel
  have hsep:=norm_le_norm_sub_add (GeneralPairs.q y) (GeneralPairs.q (Z v))
  rw [he] at hsep
  have hqref:= (href v hv.1).2.2.2
  refine ⟨hm,(hm0.trans (div_le_div_of_nonneg_right hms (by norm_num))).trans_eq (by ring),?_⟩
  change ‖GeneralPairs.q y‖≤7*(C.Kout+v)
  have hdiff:=norm_sub_le (m₁ y-b-m₁ (Z v)) (m₂ y-b-m₂ (Z v))
  change _≤m at hdiff
  change ‖GeneralPairs.q (Z v)‖≤6*(C.Kout+v) at hqref
  linarith only [hsep,hdiff,hms,hqref,hK,hv.1]

end EulerLean.Patch.BootstrapAdjacentGrowth
