import EulerLean.Patch.BootstrapAdjacentTaylor
import EulerLean.Patch.BootstrapAdjacentDipole
import EulerLean.Patch.MatchedOutgoingPhysicalGradient

/-! The actual adjacent contribution in (5.3), expressed as the
physical derivative of the canonical velocity at the receiver point. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentPhysicalGradient
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 CanonicalSpatialRescaling KernelGradient RemoteGradient
open BootstrapOutgoingPairReference OutgoingReceiverGradientModelHelper
open private physical_jet from EulerLean.Patch.MatchedOutgoingPhysicalGradient
open private eventually_margins from EulerLean.Patch.BootstrapOutgoingPairComparison
open scoped ENNReal

def impulseCoefficient (C:Constants) (r:Reference) : ℝ := 1024*BootstrapDonorCost.coefficient C r*Real.exp 64

def price (q L E A t s D:ℝ) (k:ℕ) (C:Constants) (r:Reference) : ℝ :=
  let σ:=sigma q L k
  let γ:=Gamma q L (k+1)/Gamma q L k
  let ρ:=timeRatio q L k
  let age:=t/tau q L k
  BootstrapAdjacentTaylor.cost C*(σ+(γ/σ)*s)/D*((ρ+s)+ρ*(eta q L (k+1))^2)+
    6*A*(E*(ρ+s)+320*(tau q L k*Scales.h L^beta q)*(ρ*s+s^2))+
    impulseCoefficient C r*(positionRatio q L k)^2*(ρ*age+age^2)

def Point {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (C:Constants) (r:Reference)
    (k:ℕ) (tin v θ E A:ℝ) (X:Plane) : Prop :=
  let n:=k+1
  let τ:=tau q L k
  let dR:=d q L k
  let Γ:=Gamma q L n
  let γ:=Γ/Gamma q L k
  let ρ:=timeRatio q L k
  let t:=time tin (tau q L n) v
  let μ:=canonicalTags h 1
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity Γ (μ n) tin t
  let Z:=dR⁻¹ • X-dR⁻¹ • c
  let U:=canonicalVelocity (ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>μ n i t))
  let Q:=thirdContraction Z (γ^2 • ReceiverCoefficient.actualMoment (normalizedShift r) ρ θ (ρ*v))
  HasFDerivAt U (fderiv ℝ U X) X ∧ 0<‖Z‖ ∧ R L k/2≤‖Z‖*dR ∧ ‖Z‖*dR≤2*R L k ∧
    γ^2/‖Z‖^4≤16*epsilon q L k ∧
    ‖τ • fderiv ℝ U X-Q‖/epsilon q L k≤16*price q L E A t (ρ*v) ‖Z‖ k C r

theorem exists_bound_of_zero {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ A≥(1:ℝ),∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ}, (hg:Regime C B r h H) →
      BootstrapDonorImpulse.InitiallyZero h → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → BootstrapAdjacentGrowth.error hg (k+1) tin≤z₀ →
      let E:=BootstrapAdjacentGrowth.error hg (k+1) tin+(eta q L (k+1))^2
      let turn:=hg.2.2.choose (k+1)*r.baseDirection
      E≤1 ∧ ∀v∈Icc (0:ℝ) S,∀X∈Metric.closedBall
        (reference h 1 (time tin (tau q L (k+1)) v)+(R L k:Plane)) (2*C.δloc*R L k),
        Point h C r k tin v (Complex.arg (turn:Plane)) E A X := by
  obtain ⟨A,hA,z₀,hz,hTaylor⟩:=BootstrapAdjacentTaylor.exists_bound h3 C hC hK hArc hcone
  refine ⟨A,hA,z₀,hz,?_⟩
  filter_upwards [hTaylor,eventually_margins h3 hC.1] with L hT hl
  intro N k hq B r h H tin S hg hzero hk hout hS hend herr
  have hm:=hT hg hk hout hS hend herr
  refine ⟨hm.1,?_⟩
  intro v hv X hx
  let n:=k+1
  let μ:=canonicalTags h 1
  let τ:=tau q L k
  let dR:=d q L k
  let Γ:=Gamma q L n
  let γ:=Γ/Gamma q L k
  let ρ:=timeRatio q L k
  let t:=time tin (tau q L n) v
  let ν:=fun i=>density dR 1 (μ n i t)
  let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i) ν
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity Γ (μ n) tin t
  let Z:=dR⁻¹ • X-dR⁻¹ • c
  let D:=‖Z‖
  let e:=γ^2/D^4
  let turn:=hg.2.2.choose n*r.baseDirection
  let θ:=Complex.arg (turn:Plane)
  let E:=BootstrapAdjacentGrowth.error hg n tin+(eta q L n)^2
  let Q:=thirdContraction Z (γ^2 • ReceiverCoefficient.actualMoment (normalizedShift r) ρ θ (ρ*v))
  let I:=∫y:Plane,ω y • y
  let Pdip:=antiLinear (-2*Complex.I*star I/(star Z)^3)
  let G:=fderiv ℝ (canonicalVelocity ω) (dR⁻¹ • X)
  have ht:t∈Icc tin H:=⟨le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hv.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 (tau_pos q L n).le) tin).trans hend⟩
  have htH:t∈Icc (0:ℝ) H:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hk hout).1.trans ht.1,ht.2⟩
  have hmodel:=hm.2 v hv X hx
  have hDip:=BootstrapAdjacentDipole.bound_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2.1 hl.2.2.1 hk hout ht (hl.2.2.2 n) X hx
  have hD:0<D:=hDip.2.2.1
  have hγ:0<γ:=div_pos (Gamma_pos q L n) (Gamma_pos q L k)
  have he:0<e:=div_pos (sq_pos_of_pos hγ) (pow_pos hD 4)
  have hε:=epsilon_pos (L_pos_of_log_eight_le hl.1) q k
  have hbound:=(hmodel.2.2 θ (Circle.exp_arg turn).symm).2
  have hs:=hmodel.1.2.2.2.2.2.1
  have hi (i:Fin 4):=BootstrapArcMaterial.probability_at hg 1 htH n i
  have hj:=physical_jet (ΓD:=Γ) (d_pos q L k) (Gamma_pos q L k) (fun i=>μ n i t)
    (fun i=>(hi i).1 1) (fun i=>(hi i).1 3) X hs.1.2.2.2.2.2.2.1.differentiableAt
  have hnorm:‖G-Q‖≤‖G-(Pdip+Q)‖+‖Pdip‖:=by
    have heq:G-Q=(G-(Pdip+Q))+Pdip:=by abel
    simpa only [←heq] using norm_add_le (G-(Pdip+Q)) Pdip
  have hb:‖G-Q‖/e≤price q L E A t (ρ*v) D k C r:=by
    apply (div_le_div_of_nonneg_right hnorm he.le).trans
    rw [add_div]
    exact add_le_add hbound hDip.2.2.2.2.2.2
  have ht16:e≤16*epsilon q L k:=hDip.2.2.2.2.2.1
  have hP:0≤price q L E A t (ρ*v) D k C r:=(div_nonneg (norm_nonneg _) he.le).trans hb
  refine ⟨hj.1,hD,hDip.2.2.2.1,hDip.2.2.2.2.1,ht16,?_⟩
  change ‖(dR^2/Gamma q L k) • fderiv ℝ
    (canonicalVelocity (ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>μ n i t))) X-Q‖/
    epsilon q L k≤16*price q L E A t (ρ*v) D k C r
  rw [←hj.2]
  apply (div_le_iff₀ hε).mpr
  exact ((div_le_iff₀ he).mp hb).trans ((mul_le_mul_of_nonneg_left ht16 hP).trans_eq (by ring))

theorem exists_bound {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ A≥(1:ℝ),∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S P ψ:ℝ} {w:VortexState}, (hg:Regime C B r h H) →
      Prepared h P w ψ → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → BootstrapAdjacentGrowth.error hg (k+1) tin≤z₀ →
      let E:=BootstrapAdjacentGrowth.error hg (k+1) tin+(eta q L (k+1))^2
      let turn:=hg.2.2.choose (k+1)*r.baseDirection
      E≤1 ∧ ∀v∈Icc (0:ℝ) S,∀X∈Metric.closedBall
        (reference h 1 (time tin (tau q L (k+1)) v)+(R L k:Plane)) (2*C.δloc*R L k),
        Point h C r k tin v (Complex.arg (turn:Plane)) E A X := by
  obtain ⟨A,hA,z₀,hz,hall⟩:=exists_bound_of_zero h3 C hC hK hU hδ hArc hcone
  refine ⟨A,hA,z₀,hz,?_⟩
  filter_upwards [hall] with L applied
  intro N k hq B r h H tin S P ψ w hg hp
  exact applied hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapAdjacentPhysicalGradient
