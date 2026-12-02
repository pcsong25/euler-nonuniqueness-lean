import EulerLean.Patch.BootstrapAdjacentPole
import EulerLean.Patch.BootstrapDonorImpulseGrowth
import EulerLean.Patch.ActualCurrentImpulseDipolePaymentC1
import EulerLean.Patch.ActualReceiverModelPoleChangeC1

/-! The signed lower-order term of the adjacent density expansion.
The physical moment starts at time zero even when the exterior pole
and its associated observation clock start at a positive section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentDipole
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 CanonicalSpatialRescaling KernelGradient HierarchyQuietSelectedNeutralUpperC1
open private receiver_first dipole_scalar from EulerLean.Patch.ActualCurrentImpulseDipolePaymentC1
open private epsilon_comparison from EulerLean.Patch.ActualReceiverModelPoleChangeC1
open scoped ENNReal
variable {q L H tin t:ℝ} {N k:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

theorem bound_of_zero (hg:Regime C B r h H) (hzero:BootstrapDonorImpulse.InitiallyZero h)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (hsmall:136*Scales.h L^beta q<C.δloc)
    (hk:k+1≤N) (hout:outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin) (ht:t∈Icc tin H)
    (hsize:2*d q L (k+1)≤C.δloc*R L (k+1)) (X:Plane)
    (hx:X∈Metric.closedBall (reference h 1 t+(R L k:Plane)) (2*C.δloc*R L k)) :
    let dR:=d q L k
    let ΓR:=Gamma q L k
    let ΓD:=Gamma q L (k+1)
    let γ:=ΓD/ΓR
    let μ:=canonicalTags h 1
    let I:=impulse q L μ (k+1) t
    let ν:=fun i=>density dR 1 (μ (k+1) i t)
    let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i) ν
    let IR:=∫x:Plane,ω x • x
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity ΓD (μ (k+1)) tin t
    let Z:=dR⁻¹ • X-dR⁻¹ • c
    let D:=‖Z‖
    let dipole:=antiLinear (-2*Complex.I*star IR/(star Z)^3)
    let age:=t/tau q L k
    Integrable (fun x:Plane=>ω x • x) volume ∧ IR=(ΓR*dR)⁻¹ • I ∧
      0<D ∧ R L k/2≤D*dR ∧ D*dR≤2*R L k ∧ γ^2/D^4≤16*epsilon q L k ∧
      ‖dipole‖/(γ^2/D^4)≤1024*BootstrapDonorCost.coefficient C r*Real.exp 64*(positionRatio q L k)^2*
        (timeRatio q L k*age+age^2) := by
  let n:=k+1
  let μ:=canonicalTags h 1
  let I:=impulse q L μ n t
  let hess:=BootstrapDonorImpulse.hessian q L n
  let A:=BootstrapDonorCost.coefficient C r
  have hA:0≤A:=(BootstrapDonorCost.coefficient_pos C r).le
  have hH:0≤hess:=by dsimp only [hess,BootstrapDonorImpulse.hessian];positivity [h_pos L,R_pos L (n-1)]
  have hdR:=d_pos q L k
  have hdD:=d_pos q L n
  have hΓR:=Gamma_pos q L k
  have hΓD:=Gamma_pos q L n
  have htH:t∈Icc (0:ℝ) H:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hk hout).1.trans ht.1,ht.2⟩
  have hgeo:=BootstrapAdjacentPole.geometry hg hL hScale hsmall hk hout ht (a:=1/256) (by norm_num)
    ((show 8*(d q L (k+1)*(1/256/2))≤2*d q L (k+1) by linarith only [d_pos q L (k+1)]).trans hsize) X hx
  have hi:=receiver_first hdR hΓR (fun i=>μ n i t) (BootstrapDonorImpulse.physical hg 1 hk htH).1
  have hgrowth:=BootstrapDonorImpulse.growth_of_zero hg hzero hU hδ hArc hcone hL hScale 1 hk htH
  have hc:(d q L k)^2/Gamma q L k*R L k*hess=256*(positionRatio q L k)^2:=
    TriggeredFixedArcEntryImpulseHelper.receiver_donor_impulse_clock q L k
  have hb:=dipole_scalar hdR hΓR hdD hΓD (R_pos L k) hgeo.1 hH hA htH.1 hgeo.2.2.1 hc
    I _ hi.2 hgrowth _ rfl
  exact ⟨hi.1,hi.2,hgeo.1,hgeo.2.1,hgeo.2.2.1,
    (epsilon_comparison (L_pos_of_log_eight_le hL) hgeo.1 hgeo.2.1).2.2,hb.2⟩

theorem bound (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hp:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (hsmall:136*Scales.h L^beta q<C.δloc)
    (hk:k+1≤N) (hout:outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin) (ht:t∈Icc tin H)
    (hsize:2*d q L (k+1)≤C.δloc*R L (k+1)) (X:Plane)
    (hx:X∈Metric.closedBall (reference h 1 t+(R L k:Plane)) (2*C.δloc*R L k)) :
    let dR:=d q L k
    let ΓR:=Gamma q L k
    let ΓD:=Gamma q L (k+1)
    let γ:=ΓD/ΓR
    let μ:=canonicalTags h 1
    let I:=impulse q L μ (k+1) t
    let ν:=fun i=>density dR 1 (μ (k+1) i t)
    let ω:=ClusterEnergy.vorticity (fun i=>γ*strength i) ν
    let IR:=∫x:Plane,ω x • x
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity ΓD (μ (k+1)) tin t
    let Z:=dR⁻¹ • X-dR⁻¹ • c
    let D:=‖Z‖
    let dipole:=antiLinear (-2*Complex.I*star IR/(star Z)^3)
    let age:=t/tau q L k
    Integrable (fun x:Plane=>ω x • x) volume ∧ IR=(ΓR*dR)⁻¹ • I ∧
      0<D ∧ R L k/2≤D*dR ∧ D*dR≤2*R L k ∧ γ^2/D^4≤16*epsilon q L k ∧
      ‖dipole‖/(γ^2/D^4)≤1024*BootstrapDonorCost.coefficient C r*Real.exp 64*(positionRatio q L k)^2*
        (timeRatio q L k*age+age^2) := by
  exact bound_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp) hU hδ hArc hcone hL hScale hsmall hk hout ht hsize X hx

end EulerLean.Patch.BootstrapAdjacentDipole
