import EulerLean.Patch.BootstrapAdjacentGrowth
import EulerLean.Patch.BootstrapAdjacentDipole
import EulerLean.Patch.MatchedOutgoingMomentOrigin

/-! Page 44. Moving the actual neutral transported tensor from the
exterior trajectory to the unsigned donor centroid retains both signed
cross terms with the physical impulse, including its pre-entry history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentMomentOrigin
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 CanonicalSpatialRescaling KernelGradient SignedMoment RemoteGradient ComplexMomentTensor
open private origin_cost from EulerLean.Patch.MatchedOutgoingMomentOrigin
open private eventually_margins from EulerLean.Patch.BootstrapOutgoingPairComparison
open scoped ENNReal

def Change {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (C:Constants) (r:Reference)
    (k:ℕ) (tin v:ℝ) (X:Plane) : Prop :=
  let n:=k+1
  let t:=time tin (tau q L n) v
  let μ:=canonicalTags h 1 n
  let dR:=d q L k
  let γ:=Gamma q L n/Gamma q L k
  let σ:=sigma q L k
  let ρ:=timeRatio q L k
  let ν:=fun i=>density dR 1 (μ i t)
  let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i) ν
  let I:=∫y:Plane,ω y • y
  let c:=SourceRigidResidual.mean (fun i=>center (ν i))
  let b:=dR⁻¹ • CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin t
  let z:=dR⁻¹ • X-b
  let M:=tensorMoment ω c-tensorMoment ω b
  let Q:=thirdContraction z (tensorMoment ω c)-thirdContraction z (tensorMoment ω b)
  let shift:=(σ+(γ/σ)*(ρ*v))/16
  let age:=t/tau q L k
  let J:=1024*BootstrapDonorCost.coefficient C r*Real.exp 64*(positionRatio q L k)^2*(ρ*age+age^2)
  0<‖z‖ ∧ (∫y:Plane,ω y)=0 ∧ Integrable (fun y:Plane=>ω y • y) volume ∧
    I=(Gamma q L k*dR)⁻¹ • HierarchyQuietSelectedNeutralUpperC1.impulse q L (canonicalTags h 1) n t ∧
    c=dR⁻¹ • SourceRigidResidual.mean (fun i=>center (μ i t)) ∧ ‖c-b‖≤shift ∧
    Integrable (fun y:Plane=>ω y • tensor (y-b) (y-b)) volume ∧ Integrable (fun y:Plane=>ω y • tensor (y-c) (y-c)) volume ∧
    M=-(tensor (c-b) I+tensor I (c-b)) ∧ ‖M‖/γ^2≤shift/‖z‖*J ∧
    Q=antiLinear (6*Complex.I*star (c-b)*star I/(star z)^4) ∧ ‖Q‖/(γ^2/‖z‖^4)≤3*(shift/‖z‖)*J

theorem eventually_change_of_zero {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ}, (hg:Regime C B r h H) →
      BootstrapDonorImpulse.InitiallyZero h → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → BootstrapAdjacentGrowth.error hg (k+1) tin≤z₀ →
      ∀v∈Icc (0:ℝ) S,∀X∈Metric.closedBall (reference h 1 (time tin (tau q L (k+1)) v)+(R L k:Plane))
        (2*C.δloc*R L k),Change h C r k tin v X := by
  obtain ⟨_,_,z₀,hz,hgrows⟩:=BootstrapAdjacentGrowth.exists_allowance h3 C hC hK hArc hcone
  refine ⟨z₀,hz,?_⟩
  filter_upwards [hgrows,eventually_margins h3 hC.1] with L hgrows hl
  intro N k hq B r h H tin S hg hzero hk hout hS hend herr v hv X hx
  let n:=k+1
  let t:=time tin (tau q L n) v
  let μ:=canonicalTags h 1 n
  let dR:=d q L k
  let dD:=d q L n
  let γ:=Gamma q L n/Gamma q L k
  let σ:=sigma q L k
  let ρ:=timeRatio q L k
  let ν:=fun i=>density dR 1 (μ i t)
  let y:=fun i=>center (density dD 1 (μ i t))
  let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i) ν
  let m:=SourceRigidResidual.mean (fun i=>center (μ i t))
  let c:=SourceRigidResidual.mean (fun i=>center (ν i))
  let ext:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) μ tin t
  let b:=dR⁻¹ • ext
  let z:=dR⁻¹ • X-b
  let rad:=C.δloc*R L n/dR
  let centerBall:=dR⁻¹ • (reference h 1 t+(R L n:Plane))
  have hdR:0<dR:=d_pos q L k
  have hdD:0<dD:=d_pos q L n
  have hγ:0<γ:=div_pos (Gamma_pos q L n) (Gamma_pos q L k)
  have hσ:0<σ:=sigma_pos q L k
  have ht:t∈Icc tin H:=⟨le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hv.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 (tau_pos q L n).le) tin).trans hend⟩
  have htH:t∈Icc (0:ℝ) H:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hk hout).1.trans ht.1,ht.2⟩
  have hrows (i:Fin 4):=BootstrapArcMaterial.probability_at hg 1 htH n i
  have hcar (i:Fin 4):=BootstrapChartMaterial.macro_carrier hg 1 htH hk i
  have hprob (i:Fin 4):=SourceProbabilityMoments.probability hdR ((hrows i).1 1) ((hrows i).1 ⊤)
    (hrows i).2.1 (hrows i).2.2.1 (hcar i)
  have h1:=ClusterEnergy.memLp_vorticity (fun i=>γ*strength i) ν (fun i=>(hprob i).1)
  have htop:=ClusterEnergy.memLp_vorticity (fun i=>γ*strength i) ν (fun i=>(hprob i).2.1)
  have hmass:(∫x:Plane,ω x)=0:=ClusterEnergy.neutral_of_unit_masses _ ν
    (fun i=>(hprob i).1) (fun i=>(hprob i).2.2.2.1) (by simp [Fin.sum_univ_four,strength])
  have hsup:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall 0 (rad+‖centerBall‖)→ω x=0:=by
    apply ClusterEnergy.support_vorticity _ ν
    intro i
    filter_upwards [(hprob i).2.2.2.2] with x hx hout
    have hin:Metric.closedBall centerBall rad⊆Metric.closedBall (0:Plane) (rad+‖centerBall‖):=
      Metric.closedBall_subset_closedBall' (by rw [dist_zero_right])
    exact hx fun hm=>hout (hin hm)
  have hcent (i:Fin 4):center (ν i)=dR⁻¹ • center (μ i t):=(SourceProbabilityMoments.centroid hdR ((hrows i).1 ⊤) (hcar i)).2.2
  have hy (i:Fin 4):y i=dD⁻¹ • center (μ i t):=(SourceProbabilityMoments.centroid hdD ((hrows i).1 ⊤) (hcar i)).2.2
  have hc:c=dR⁻¹ • m:=by simp only [c,m,SourceRigidResidual.mean,Vortex.centroid,hcent,Complex.real_smul];ring
  have hm:SourceRigidResidual.mean y=dD⁻¹ • m:=by simp only [m,SourceRigidResidual.mean,Vortex.centroid,hy,Complex.real_smul];ring
  have hscale:σ*dD⁻¹=dR⁻¹:=by change (dD/dR)*dD⁻¹=dR⁻¹;field_simp
  have heq:c-b=σ • (SourceRigidResidual.mean y-dD⁻¹ • ext):=by rw [hc,hm,smul_sub,smul_smul,smul_smul,hscale]
  have hr:ρ=σ^2/γ:=by
    dsimp only [ρ,timeRatio,tau,σ,sigma,γ,n]
    field_simp [(Gamma_pos q L k).ne',(Gamma_pos q L (k+1)).ne',(d_pos q L k).ne',(d_pos q L (k+1)).ne']
  have hdisp:‖c-b‖≤(σ+(γ/σ)*(ρ*v))/16:=by
    have ho:=((hgrows hg hk hout hS hend herr).2.2.2 v hv).2.1
    change ‖SourceRigidResidual.mean y-dD⁻¹ • ext‖≤(1+v)/16 at ho
    rw [heq,norm_smul,Real.norm_of_nonneg hσ.le,hr]
    exact (mul_le_mul_of_nonneg_left ho hσ.le).trans_eq (by field_simp [hσ.ne',hγ.ne'])
  have hI:=BootstrapAdjacentDipole.bound_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2.1 hl.2.2.1 hk hout ht (hl.2.2.2 n) X hx
  have hcost:=origin_cost (memLp_one_iff_integrable.mp h1) htop hsup hmass b c z hγ hI.2.2.1 hdisp hI.2.2.2.2.2.2
  exact ⟨hI.2.2.1,hmass,hI.1,hI.2.1,hc,hdisp,hcost⟩

theorem eventually_change {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S P ψ:ℝ} {w:VortexState}, (hg:Regime C B r h H) →
      Prepared h P w ψ → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → BootstrapAdjacentGrowth.error hg (k+1) tin≤z₀ →
      ∀v∈Icc (0:ℝ) S,∀X∈Metric.closedBall (reference h 1 (time tin (tau q L (k+1)) v)+(R L k:Plane))
        (2*C.δloc*R L k),Change h C r k tin v X := by
  obtain ⟨z₀,hz,hall⟩:=eventually_change_of_zero h3 C hC hK hU hδ hArc hcone
  refine ⟨z₀,hz,?_⟩
  filter_upwards [hall] with L applied
  intro N k hq B r h H tin S P ψ w hg hp
  exact applied hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapAdjacentMomentOrigin
