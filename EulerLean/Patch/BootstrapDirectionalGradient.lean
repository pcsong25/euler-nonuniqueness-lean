import EulerLean.Patch.BootstrapDirectionalDonor
import EulerLean.Patch.BootstrapAdjacentPhysicalGradient

/-! Receiver-scale physical Taylor expansion using the measured error
of the chosen outgoing reference throughout the entire comparison. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDirectionalGradient
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 CanonicalSpatialRescaling KernelGradient RemoteGradient BootstrapOutgoingPairReference
open BootstrapScatteringDirection BootstrapAdjacentPhysicalGradient
open private receiver_model_at from EulerLean.Patch.HierarchyOutgoingPairReceiverModelC1
open private actual_receiver_costs_at sharp_stage_at from EulerLean.Patch.OutgoingSharpStagePaymentC1
open private receiver_gradient_model_at from EulerLean.Patch.OutgoingReceiverGradientModelC1
open private physical_jet from EulerLean.Patch.MatchedOutgoingPhysicalGradient
open private eventually_margins from EulerLean.Patch.BootstrapOutgoingPairComparison
open scoped ENNReal

theorem exists_bound_of_zero {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃A≥(1:ℝ),∃ζ₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ},Regime C B r h H →
      BootstrapDonorImpulse.InitiallyZero h → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → ∀e:Circle,error h r (k+1) tin e≤ζ₀ →
      let E:=error h r (k+1) tin e+(eta q L (k+1))^2
      E≤1 ∧ ∀v∈Icc (0:ℝ) S,∀X∈Metric.closedBall
        (reference h 1 (time tin (tau q L (k+1)) v)+(R L k:Plane)) (2*C.δloc*R L k),
        Point h C r k tin v (Complex.arg (e:Plane)) E A X := by
  obtain ⟨G,hG,A,hA,ζ₀,hζ,hstage⟩:=BootstrapDirectionalDonor.exists_constants h3 C hC hK hArc hcone
  refine ⟨A,hA,ζ₀,hζ,?_⟩
  filter_upwards [hstage,eventually_margins h3 hC.1,
    BootstrapDonorMaterial.eventually_all_four h3 C hC (Rcore:=1/256) (by norm_num)] with L hstage hl hfour
  intro N k hq B r h H tin S hg hzero hk hout hS hend e herr
  have hst:=hstage hg hk hout hS hend e herr
  refine ⟨hst.2.1,?_⟩
  intro v hv X hx
  let n:=k+1
  let μ:=canonicalTags h 1
  let u:=normalizedShift r
  let dR:=d q L k
  let Γ:=Gamma q L n
  let γ:=Γ/Gamma q L k
  let ρ:=timeRatio q L k
  let t:=time tin (tau q L n) v
  let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i) (fun i=>density dR 1 (μ n i t))
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity Γ (μ n) tin t
  let Z:=dR⁻¹ • X-dR⁻¹ • c
  let α:=γ^2/‖Z‖^4
  let θ:=Complex.arg (e:Plane)
  let E:=error h r n tin e+(eta q L n)^2
  let Q:=thirdContraction Z (γ^2 • ReceiverCoefficient.actualMoment u ρ θ (ρ*v))
  let I:=∫y:Plane,ω y • y
  let Dip:=antiLinear (-2*Complex.I*star I/(star Z)^3)
  let Der:=fderiv ℝ (canonicalVelocity ω) (dR⁻¹ • X)
  have ht:t∈Icc tin H:=⟨le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hv.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 (tau_pos q L n).le) tin).trans hend⟩
  have htH:t∈Icc (0:ℝ) H:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hk hout).1.trans ht.1,ht.2⟩
  have hD:=BootstrapAdjacentPole.geometry hg hl.1 hl.2.1 hl.2.2.1 hk hout ht (a:=1/256) (by norm_num)
    ((show 8*(d q L n*(1/256/2))≤2*d q L n by linarith only [d_pos q L n]).trans (hl.2.2.2 n)) X hx
  have hshape:=BootstrapOutgoingPairGeometry.at_time hg hArc hcone hK hk hout hv.1 ht.2
  have hnow:=hst.2.2.2 v hv
  have hModel:=receiver_model_at u e hnow.1 hv.1 (zero_le_one.trans hA)
  have hu:=normalized_shift hg.2.1 hK
  have hjet:=hu.2.1 v (hu.1.trans_le hv.1)
  have hpair:0<C.Cpair:=hC.2.2.2.2.2.2.2.2.2.2.1
  have hcost:=actual_receiver_costs_at u e hModel (hfour hg hk hout hS hend)
    (ap:=1/4) (by norm_num) (by norm_num) (by norm_num) hv hK (by positivity) (zero_le_one.trans hG)
    hst.2.2.1 hjet.2 hjet.1 hnow.2.1
    ⟨⟨(by norm_num:(1:ℝ)/4<1/2).trans_le hshape.2.1.1,hshape.2.1.2⟩,
      ⟨(by norm_num:(1:ℝ)/4<1/2).trans_le hshape.2.2.1.1,hshape.2.2.1.2⟩,hnow.2.2.2⟩ X hD.1
  have hTaylor:=receiver_gradient_model_at u e X (sharp_stage_at u e X hcost hD.1 hD.2.2.2.1 hD.2.2.2.2)
  have hI:=BootstrapAdjacentDipole.bound_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2.1 hl.2.2.1 hk hout ht (hl.2.2.2 n) X hx
  have hα:0<α:=div_pos (sq_pos_of_pos (div_pos (Gamma_pos q L n) (Gamma_pos q L k))) (pow_pos hD.1 4)
  have hε:=epsilon_pos (L_pos_of_log_eight_le hl.1) q k
  have hbound:=(hTaylor.2.2 θ (Circle.exp_arg e).symm).2
  have hs:=hTaylor.1.2.2.2.2.2.1
  have hi (i:Fin 4):=BootstrapArcMaterial.probability_at hg 1 htH n i
  have hj:=physical_jet (ΓD:=Γ) (d_pos q L k) (Gamma_pos q L k) (fun i=>μ n i t)
    (fun i=>(hi i).1 1) (fun i=>(hi i).1 3) X hs.1.2.2.2.2.2.2.1.differentiableAt
  have hnorm:‖Der-Q‖≤‖Der-(Dip+Q)‖+‖Dip‖:=by
    have he:Der-Q=(Der-(Dip+Q))+Dip:=by abel
    simpa only [←he] using norm_add_le (Der-(Dip+Q)) Dip
  have hb:‖Der-Q‖/α≤price q L E A t (ρ*v) ‖Z‖ k C r:=by
    apply (div_le_div_of_nonneg_right hnorm hα.le).trans
    rw [add_div]
    exact add_le_add hbound hI.2.2.2.2.2.2
  have h16:α≤16*epsilon q L k:=hI.2.2.2.2.2.1
  have hP:0≤price q L E A t (ρ*v) ‖Z‖ k C r:=(div_nonneg (norm_nonneg _) hα.le).trans hb
  refine ⟨hj.1,hD.1,hI.2.2.2.1,hI.2.2.2.2.1,h16,?_⟩
  change ‖(dR^2/Gamma q L k) • fderiv ℝ
    (canonicalVelocity (ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>μ n i t))) X-Q‖/
    epsilon q L k≤16*price q L E A t (ρ*v) ‖Z‖ k C r
  rw [←hj.2]
  exact (div_le_iff₀ hε).mpr (((div_le_iff₀ hα).mp hb).trans ((mul_le_mul_of_nonneg_left h16 hP).trans_eq (by ring)))

theorem exists_bound {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃A≥(1:ℝ),∃ζ₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S P ψ:ℝ} {w:VortexState},Regime C B r h H →
      Prepared h P w ψ → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → ∀e:Circle,error h r (k+1) tin e≤ζ₀ →
      let E:=error h r (k+1) tin e+(eta q L (k+1))^2
      E≤1 ∧ ∀v∈Icc (0:ℝ) S,∀X∈Metric.closedBall
        (reference h 1 (time tin (tau q L (k+1)) v)+(R L k:Plane)) (2*C.δloc*R L k),
        Point h C r k tin v (Complex.arg (e:Plane)) E A X := by
  obtain ⟨A,hA,z₀,hz,hall⟩:=exists_bound_of_zero h3 C hC hK hU hδ hArc hcone
  refine ⟨A,hA,z₀,hz,?_⟩
  filter_upwards [hall] with L applied
  intro N k hq B r h H tin S P ψ w hg hp
  exact applied hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapDirectionalGradient
