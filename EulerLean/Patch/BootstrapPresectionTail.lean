import EulerLean.Patch.BootstrapPresectionDonor
import EulerLean.Patch.PresectionUpperForcing

/-! The two native upper-source fields on the whole closed preliminary interval.
Their original-age moments and first two spatial derivatives have the source
price of p. 55, including the strictly deeper dipole and quadrupole. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionTail
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedNeutralUpperC1 ActivatedLargerObserverTailBounds PresectionComparisonClock
open scoped ENNReal
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedSpace
variable {q L H te t : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
variable {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}

def coefficient (C:Constants) (r:Reference) : ℝ :=
  384*BootstrapDonorTails.impulseCoefficient C r+1536*BootstrapDonorCost.coefficient C r

theorem sums (hg : Regime C B r h H) (hz : BootstrapDonorImpulse.InitiallyZero h)
    (hu : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (ha : C.δarc≤1/128) (hk : 4≤C.c₀*C.Kout)
    (hl : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L) (hn : n+1≤N)
    (hd : outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (ht : t∈Icc (0:ℝ) te) (hs : t/tau q L n≤1) (b : Fin 2) :
    let J:=Finset.Ico (n+1) (N+1)
    let μ:=canonicalTags h b
    let I:=(tau q L n/(R L n)^3)*(∑j∈J,‖impulse q L μ j t‖)
    let V:=(tau q L n/(R L n)^4)*(∑j∈J,Gamma q L j*groupedCost μ j t)
    let f:=epsilon q L n*source q L n (t/tau q L n)
    I≤4*BootstrapDonorTails.impulseCoefficient C r*f ∧ V≤2*BootstrapDonorCost.coefficient C r*f := by
  let μ:=canonicalTags h b
  let CI:=BootstrapDonorTails.impulseCoefficient C r
  let CB:=BootstrapDonorCost.coefficient C r
  let ε:=epsilon q L n
  let s:=t/tau q L n
  have hCB:0≤CB:=(BootstrapDonorCost.coefficient_pos C r).le
  have hCI:0≤CI:=by dsimp only [CI,BootstrapDonorTails.impulseCoefficient];positivity
  have he:0≤ε:=(epsilon_pos (L_pos_of_log_eight_le hl) q n).le
  obtain ⟨hBa,hIa,hdeep⟩:=BootstrapPresectionDonor.moments hg hz hu hδ ha hk hl hscale hn hd ht b
  obtain ⟨hi,hb⟩:=PresectionTailWeights.bounds hg.1 hl hCI hCB ht.1 hn (fun j=>‖impulse q L μ j t‖)
    (fun j=>groupedCost μ j t) hIa hBa (fun j hj=>(hdeep j hj).2) (fun j hj=>(hdeep j hj).1)
  obtain ⟨hpI,hpB,_,_⟩:=prices hg.1 hl ⟨div_nonneg ht.1 (tau_pos q L n).le,hs⟩ n
  constructor
  · exact hi.trans ((mul_assoc (CI*ε) _ _).le.trans ((mul_le_mul_of_nonneg_left hpI (mul_nonneg hCI he)).trans_eq (by ring)))
  · exact hb.trans ((mul_le_mul_of_nonneg_left hpB (mul_nonneg hCB he)).trans_eq (by ring))

theorem fields (hg : Regime C B r h H) (hz : BootstrapDonorImpulse.InitiallyZero h)
    (hu : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (ha : C.δarc≤1/128) (hk : 4≤C.c₀*C.Kout)
    (hl : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L) (hn : n+1≤N)
    (hd : outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (ht : t∈Icc (0:ℝ) te) (hs : t/tau q L n≤1) (b : Fin 2) :
    let μ:=canonicalTags h b
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    let τ:=tau q L n
    let Rn:=R L n
    let f:=epsilon q L n*source q L n (t/τ)
    let P:=coefficient C r*f
    tailWeight q L t N n μ≤P ∧ ∀k≤n,∀x∈Metric.closedBall (reference h b t+(R L k:Plane)) (2*C.δloc*R L k),
      HasFDerivAt U (fderiv ℝ U x) x ∧ HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      (τ/Rn)*‖U x‖≤P ∧ τ*‖fderiv ℝ U x‖≤P ∧ (τ*Rn)*‖fderiv ℝ (fderiv ℝ U) x‖≤P := by
  let μ:=canonicalTags h b
  let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  let CI:=BootstrapDonorTails.impulseCoefficient C r
  let CB:=BootstrapDonorCost.coefficient C r
  let τ:=tau q L n
  let Rn:=R L n
  let f:=epsilon q L n*source q L n (t/τ)
  let J:=Finset.Ico (n+1) (N+1)
  let I:=(τ/Rn^3)*(∑j∈J,‖impulse q L μ j t‖)
  let V:=(τ/Rn^4)*(∑j∈J,Gamma q L j*groupedCost μ j t)
  have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans (BootstrapOutgoingPairGeometry.entry_mem hg hn hd).2⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,htH.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hCB:0≤CB:=(BootstrapDonorCost.coefficient_pos C r).le
  have hCI:0≤CI:=by dsimp only [CI,BootstrapDonorTails.impulseCoefficient];positivity
  have hf:0≤f:=mul_nonneg (epsilon_pos (L_pos_of_log_eight_le hl) q n).le
    ((timeRatio_pos q L n).le.trans (prices hg.1 hl ⟨div_nonneg ht.1 (tau_pos q L n).le,hs⟩ n).2.2.2)
  obtain ⟨hi,hv⟩:=sums hg hz hu hδ ha hk hl hscale hn hd ht hs b
  change I≤4*CI*f at hi
  change V≤2*CB*f at hv
  have cost (a b:ℝ) (ha:a∈Icc (0:ℝ) 96) (hb:b∈Icc (0:ℝ) 768):
      a*I+b*V≤coefficient C r*f:=by
    have h1:4*CI*f≥0:=by positivity
    have h2:2*CB*f≥0:=by positivity
    exact (add_le_add ((mul_le_mul_of_nonneg_left hi ha.1).trans (mul_le_mul_of_nonneg_right ha.2 h1))
      ((mul_le_mul_of_nonneg_left hv hb.1).trans (mul_le_mul_of_nonneg_right hb.2 h2))).trans_eq
        (by dsimp only [coefficient,CI,CB];ring)
  constructor
  · exact (show tailWeight q L t N n μ=16*I+96*V by dsimp only [tailWeight,I,V];ring).le.trans
      (cost 16 96 (by constructor <;>norm_num) (by constructor <;>norm_num))
  · intro k hkn x hx
    have h0:=on_unit h hg.1 b
    have hi0 (j:ℕ) (i:Fin 4):=disk_properties h b j i
    obtain ⟨hsp,_,_,hV,hD,hH⟩:=HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hl hg.2.1.1.1.le
      hg.2.1.1.2.1.le hkn h0.1 μ (initial h b) (fun j _ i=>(h0.2.2 j i).1)
      (fun j _ i=>(hi0 j i).1 1) (fun j _ i=>(hi0 j i).1 ⊤)
      (fun j _ i=>Eventually.of_forall (hi0 j i).2.1) (fun j _ i=>(hi0 j i).2.2.1)
      t ht1 (reference h b t) x (fun j hj i=>BootstrapChartMaterial.macro_carrier hg b htH hj i) hx
    obtain ⟨_,_,_,_,_,_,_,_,_,hFD,hHD,_,_⟩:=hsp
    refine ⟨hFD.differentiableAt.hasFDerivAt,hHD.differentiableAt.hasFDerivAt,?_,?_,?_⟩
    · exact hV.trans (by simpa only [I,V,J,τ,Rn,impulse,groupedCost,SourceRigidResidual.mean,mul_assoc]
        using (cost 4 16 (by constructor <;> norm_num) (by constructor <;> norm_num)))
    · exact hD.trans (by simpa only [I,V,J,τ,Rn,impulse,groupedCost,SourceRigidResidual.mean,mul_assoc]
        using (cost 16 96 (by constructor <;> norm_num) (by constructor <;> norm_num)))
    · exact hH.trans (by simpa only [I,V,J,τ,Rn,impulse,groupedCost,SourceRigidResidual.mean,mul_assoc]
        using (cost 96 768 (by constructor <;> norm_num) (by constructor <;> norm_num)))

end EulerLean.Patch.BootstrapPresectionTail
