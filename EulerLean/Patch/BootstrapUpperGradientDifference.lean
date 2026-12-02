import EulerLean.Patch.BootstrapAdjacentLine
import EulerLean.Patch.BootstrapQuietUpperMacro
import EulerLean.Patch.BootstrapUpperGradientEnvelope

/-! Equations (5.3) and (5.4) at both material receiver means and at
nearby points on their respective histories. The quadrupole always uses
the line between the two triggered means and the matched donor rotation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUpperGradientDifference
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1 KernelGradient RemoteGradient BootstrapOutgoingPairReference
open BootstrapAdjacentLine BootstrapUpperGradientEnvelope
open private nominal_le from EulerLean.Patch.UpperGradientMaterialMeans
open private upper_adjacent_split from EulerLean.Patch.PhysicalTriggeredQuietUpperDifferenceC1
open private eventually_margins from EulerLean.Patch.BootstrapOutgoingPairComparison

def Expansion {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (r:Reference)
    (k:ℕ) (t s₀ s θ E A:ℝ) (XT XQ:Plane) : Prop :=
  let τ:=tau q L k
  let X:=(d q L k)⁻¹ • (mean h 1 k t-mean h 1 (k+1) t)
  let γ:=Gamma q L (k+1)/Gamma q L k
  let ρ:=timeRatio q L k
  let U:=fun b=>HierarchyNormalizedRemoteSplit.upper q L N k strength (canonicalTags h b) t
  let G:=τ • (fderiv ℝ (U 1) XT-fderiv ℝ (U 0) XQ)
  let Q:=thirdContraction X (γ^2 • ReceiverCoefficient.actualMoment (normalizedShift r) ρ θ s)
  D q L k/2≤‖X‖ ∧ ‖X‖≤2*D q L k ∧
    HasFDerivAt (U 1) (fderiv ℝ (U 1) XT) XT ∧ HasFDerivAt (U 0) (fderiv ℝ (U 0) XQ) XQ ∧
    ∃ Rem:Plane→L[ℝ]Plane,G=Q+Rem ∧
      ‖Rem‖≤A*epsilon q L k*(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k

theorem exists_bound_of_zero {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (r:Reference) (W:ℝ) (hW:0≤W) :
    ∃ A≥(1:ℝ),∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {h:Pair q L N hq} {H tin S:ℝ}, (hg:Regime C B r h H) →
      BootstrapDonorImpulse.InitiallyZero h → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → BootstrapAdjacentGrowth.error hg (k+1) tin≤z₀ →
      let E:=BootstrapAdjacentGrowth.error hg (k+1) tin+(eta q L (k+1))^2
      let θ:=Complex.arg (hg.2.2.choose (k+1)*r.baseDirection:Circle)
      ∀v∈Icc (0:ℝ) S,let t:=time tin (tau q L (k+1)) v
        ∀XT∈Metric.closedBall (mean h 1 k t) (W*d q L k),∀XQ∈Metric.closedBall (mean h 0 k t) (W*d q L k),
          Expansion h r k t (tin/tau q L k) (timeRatio q L k*v) θ E A XT XQ := by
  obtain ⟨A,hA,z₀,hz,hPhysical⟩:=BootstrapAdjacentPhysicalGradient.exists_bound_of_zero h3 C hC hK hU hδ hArc hcone
  let Ctot:=coefficient C r A W
  refine ⟨max Ctot 1,le_max_right _ _,z₀,hz,?_⟩
  filter_upwards [hPhysical,eventually_margins h3 hC.1,ConcentricMarginParameters.eventually_margin
    (half_pos hC.1) (8*W)] with L hPhysical hl hw
  intro N k hq B h H tin S hg hzero hk hout hS hend herr
  dsimp only
  intro v hv XT hXT XQ hXQ
  let n:=k+1
  let μ:=canonicalTags h 1
  let τ:=tau q L k
  let τD:=tau q L n
  let dR:=d q L k
  let γ:=Gamma q L n/Gamma q L k
  let ρ:=timeRatio q L k
  let t:=time tin τD v
  let s:=ρ*v
  let s₀:=tin/τ
  let θ:=Complex.arg (hg.2.2.choose n*r.baseDirection:Circle)
  let E:=BootstrapAdjacentGrowth.error hg n tin+(eta q L n)^2
  let Z₀:=dR⁻¹ • (mean h 1 k t-mean h 1 n t)
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L n) (μ n) tin t
  let z:=dR⁻¹ • XT-dR⁻¹ • c
  let M:=γ^2 • ReceiverCoefficient.actualMoment (normalizedShift r) ρ θ s
  let Q:=thirdContraction Z₀ M
  let Qext:=thirdContraction z M
  let U:=fun b=>HierarchyNormalizedRemoteSplit.upper q L N k strength (canonicalTags h b) t
  let Dfield:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  let V:=canonicalVelocity (ClusterEnergy.vorticity (fun i=>Gamma q L n*strength i) (fun i=>μ n i t))
  let G:=τ • (fderiv ℝ (U 1) XT-fderiv ℝ (U 0) XQ)
  let ε:=epsilon q L k
  have hLL:=L_pos_of_log_eight_le hl.1
  have hε:0<ε:=epsilon_pos hLL q k
  have hτ:0<τ:=tau_pos q L k
  have hτD:0<τD:=tau_pos q L n
  have hs:0≤s:=mul_nonneg (timeRatio_pos q L k).le hv.1
  have ht:t∈Icc tin H:=⟨le_add_of_nonneg_right (mul_nonneg hτD.le hv.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 hτD.le) tin).trans hend⟩
  have htin:=BootstrapOutgoingPairGeometry.entry_mem hg hk hout
  have htH:t∈Icc (0:ℝ) H:=⟨htin.1.trans ht.1,ht.2⟩
  have hsize:W*dR≤C.δloc*R L k:=by
    have hh:=NormalizedSourceReceiverGeometry.physical_radius_margin h3 hLL.le hW hC.1 hw k
    change 4*(dR*W)<C.δloc*R L k at hh
    nlinarith only [hh,mul_nonneg (d_pos q L k).le hW]
  have hkR: k≤N:=(Nat.le_succ k).trans hk
  have hxT:=observer hg 1 hkR htH hsize hXT
  have hxQ:=observer hg 0 hkR htH hsize hXQ
  have hi:=hPhysical hg hzero hk hout hS hend herr
  have hpoint:=hi.2 v hv XT hxT
  obtain ⟨hV,hD,hlo,_,hEsc,hAdj⟩:=hpoint
  have hShift:=shift hg hK hl.1 hl.2.1 hl.2.2.1 hk hout ht hW hsize XT hXT θ hs hD hlo hEsc
  have hdeep:=BootstrapDonorTails.deep_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2.1 htH XT hxT
  have hquiet:=BootstrapQuietUpperMacro.bound_of_zero hg hzero hU hδ hArc hcone hl.1 hl.2.1 htH XQ hxQ
  have hrow (i:Fin 4):=BootstrapArcMaterial.probability_at hg 1 htH n i
  have hsplit:=upper_adjacent_split (q:=q) (L:=L) hk μ t (fun i=>(hrow i).1 1) (fun i=>(hrow i).1 3)
  have hUpper:=hV.add hdeep.1
  rw [←hsplit] at hUpper
  have hG:‖G-Qext‖/ε≤16*BootstrapAdjacentPhysicalGradient.price q L E A t s ‖z‖ k C r+
      deepPrice q L t k C r+quietPrice q L t k:=by
    change ‖τ • (fderiv ℝ (U 1) XT-fderiv ℝ (U 0) XQ)-Qext‖/ε≤_
    have heq:fderiv ℝ (U 1) XT=fderiv ℝ V XT+fderiv ℝ Dfield XT:=hUpper.fderiv
    rw [heq,smul_sub,smul_add]
    have hnorm (a b c Q:Plane→L[ℝ]Plane):‖a+b-c-Q‖≤‖a-Q‖+‖b‖+‖c‖:=by
      rw [show a+b-c-Q=(a-Q+b)-c by abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    apply (div_le_div_of_nonneg_right (hnorm _ _ _ _) hε.le).trans
    simp only [add_div,norm_smul,Real.norm_of_nonneg hτ.le]
    exact add_le_add (add_le_add hAdj hdeep.2.2.1) hquiet.2.2.1
  have hζ:0≤BootstrapAdjacentGrowth.error hg n tin:=(norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE:(eta q L n)^2≤E:=le_add_of_nonneg_left hζ
  have hNom:=nominal_le (q:=q) (k:=k) hLL hD hEsc
  have hage:t/τ=s₀+s:=by change (tin+τD*v)/τ=tin/τ+(τD/τ)*v;ring
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpair,_⟩:=hC
  have hprice:=pay k C r h3 hLL hK hpair.le (zero_le_one.trans hA) hW (hg.2.1.1.2.1.le.trans (by norm_num))
    ((sq_nonneg _).trans hE) (hE.trans hi.1) (div_nonneg htin.1 hτ.le) hs hage hNom
  have hsum:‖G-Q‖/ε≤‖G-Qext‖/ε+‖Qext-Q‖/ε:=by
    rw [←add_div];exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub G Qext Q) hε.le
  have hpaid:‖G-Q‖/ε≤Ctot*(1+s₀+s)^6*UpperGradientMaterialMeans.errorSize q L E s k:=
    (hsum.trans (add_le_add hG hShift.2.2)).trans hprice
  have hZ:0≤UpperGradientMaterialMeans.errorSize q L E s k:=by
    have he0:0≤E:=(sq_nonneg _).trans hE
    dsimp only [UpperGradientMaterialMeans.errorSize]
    positivity [timeRatio_pos q L k,tau_pos q L k,h_pos L,radialRatio_pos L k,radialRatio_pos L (k+1),
      sigma_pos q L k,Gamma_pos q L k,Gamma_pos q L (k+1),D_pos hLL q k]
  refine ⟨hShift.1,hShift.2.1,hUpper.differentiableAt.hasFDerivAt,hquiet.1,G-Q,by abel,?_⟩
  have hlong:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ctot 1)
    (by positivity : 0≤(1+s₀+s)^6)) hZ
  exact ((div_le_iff₀ hε).mp (hpaid.trans hlong)).trans_eq (by ring)

theorem exists_bound {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) (hK:16≤C.Kout)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (r:Reference) (W:ℝ) (hW:0≤W) :
    ∃ A≥(1:ℝ),∃ z₀>0,∀ᶠ L:ℝ in atTop,∀{N k:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {h:Pair q L N hq} {H tin S P ψ:ℝ} {w:VortexState}, (hg:Regime C B r h H) →
      Prepared h P w ψ → k+1≤N → outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L (k+1)*S≤H → BootstrapAdjacentGrowth.error hg (k+1) tin≤z₀ →
      let E:=BootstrapAdjacentGrowth.error hg (k+1) tin+(eta q L (k+1))^2
      let θ:=Complex.arg (hg.2.2.choose (k+1)*r.baseDirection:Circle)
      ∀v∈Icc (0:ℝ) S,let t:=time tin (tau q L (k+1)) v
        ∀XT∈Metric.closedBall (mean h 1 k t) (W*d q L k),∀XQ∈Metric.closedBall (mean h 0 k t) (W*d q L k),
          Expansion h r k t (tin/tau q L k) (timeRatio q L k*v) θ E A XT XQ := by
  obtain ⟨A,hA,z₀,hz,hall⟩:=exists_bound_of_zero h3 C hC hK hU hδ hArc hcone r W hW
  refine ⟨A,hA,z₀,hz,?_⟩
  filter_upwards [hall] with L applied
  intro N k hq B h H tin S P ψ w hg hp
  exact applied hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch.BootstrapUpperGradientDifference
