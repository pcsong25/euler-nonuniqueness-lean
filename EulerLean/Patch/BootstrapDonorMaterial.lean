import EulerLean.Patch.BootstrapOutgoingPairGeometry
import EulerLean.Patch.HierarchyAllFourNeutralPairsMomentSupportC1
import EulerLean.Scales.SourceEtaSmall

/-! The signed tensor in (5.8) uses the original four transported
probabilities. Every concentration bound retains the age since time zero
even when the comparison is restarted at the actual outgoing section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorMaterial
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open SourceNormalizationJetsC1
open scoped ENNReal
variable {q L H : ℝ} {N n : ℕ} {hq : 1<q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem normalized_at (hg : Regime C B r h H) (mode : Fin 2) (hn : n≤N) {t:ℝ}
    (ht:t∈Icc (0:ℝ) H) (st:Stage) (hs:inStage q L N n H C.hStar C.Rout (tags h) mode st t) (i:Fin 4) :
    let dₙ:=d q L n
    let η:=eta q L n
    let age:=t/tau q L n
    let A:=2*C.patchAllowance st
    let μ:=canonicalTags h mode n i t
    let ν:=density dₙ 1 μ
    variance μ≤A*(dₙ*η)^2 ∧ variance ν≤A*η^2 ∧
      Integrable (fun y:Plane=>ν y*‖y-center ν‖^24) volume ∧
      0≤BootstrapPatchQuantity.moment24 ν ∧
      BootstrapPatchQuantity.moment24 ν≤A*(η*(1+age))^8 ∧
      (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μ)
        (dₙ*(A*SupportScale.polynomialRadius η age))→μ x=0) ∧
      ∀rad:ℝ,(∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μ) (dₙ*rad)→μ x=0) ↔
        ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center ν) rad→ν y=0 := by
  have hd:=d_pos q L n
  have hη:=eta_pos q L n
  obtain ⟨hp,hpos,hmass,he⟩:=BootstrapArcMaterial.probability_at hg mode ht n i
  have hcar:=BootstrapChartMaterial.macro_carrier hg mode ht hn i
  have hP:=(hg.2.2.choose_spec.2.1.2.2 mode n hn t ht).2.2.1 st hs i
  rw [←quantity_congr he hd] at hP
  have hpq:=(BootstrapPatchQuantity.le_iff hd hη (div_nonneg ht.1 (tau_pos q L n).le)
    (SourceEssentialSupport.isCompact_essentialSupport (hp 1).aestronglyMeasurable
      (isCompact_closedBall _ _) hcar) (SourceEssentialSupport.nonempty_essentialSupport (hp 1) hpos hmass)).mp hP
  obtain ⟨_,_,hvar,_,_,_,hI,h24,_,h0⟩:=SourceProbabilityMoments.variance_and_twentyFourth hd (hp ⊤) hcar hpos
  have hc:=(BootstrapArcMaterial.scaling hg mode ht hn i).2.2.2.2.2.2.2.2.2.2
  dsimp only
  refine ⟨hpq.1,?_,hI,h0,?_,?_,hc⟩
  · rw [hvar]
    exact (mul_le_mul_of_nonneg_left hpq.1 (sq_nonneg _)).trans_eq (by field_simp [hd.ne'])
  · rw [BootstrapPatchQuantity.moment24,h24]
    exact (mul_le_mul_of_nonneg_left hpq.2.2.1 (pow_nonneg (inv_nonneg.mpr hd.le) 24)).trans_eq
      (by field_simp [hd.ne'])
  · filter_upwards [SourceEssentialSupport.ae_zero_outside (hp 1).aestronglyMeasurable hpos] with x hx hout
    exact hx fun hin=>hout (by simpa only [mul_left_comm (2*C.patchAllowance st)] using hpq.2.2.2 hin)

theorem eventually_all_four {q:ℝ} (h3:3≤q) (C:Constants) (hC:C.positive) {Rcore:ℝ} (hR:0<Rcore) :
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {B:BootstrapRegimeComparison.Constants}
      {r:Reference} {h:Pair q L N hq} {H tin S:ℝ},
      Regime C B r h H → n≤N → outgoing q L N n H C.hStar C.Rout (tags h)=some tin →
      0≤S → tin+tau q L n*S≤H →
      HierarchyAllFourNeutralPairsMomentSupportC1.AllFourBounds (d q L n) (tau q L n) tin Rcore
        (4*C.Cpair) (eta q L n) S (tin/tau q L n) (canonicalTags h 1 n)
        (SourceNormalizationExteriorC1.components tin (tau q L n) (d q L n) (canonicalTags h 1 n)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hp,_,_⟩:=hC
  obtain ⟨η₀,h₀,_,hsmall⟩:=SupportScale.exists_threshold (C:=4*C.Cpair) (by positivity) (half_pos hR)
  filter_upwards [SourceEtaSmall.eventually_all_small h3 h₀] with L hL
  intro N n hq B r h H tin S hg hn hout _ hend σ hσ
  let τ:=tau q L n
  let t:=time tin τ σ
  let η:=eta q L n
  let age:=tin/τ+σ
  let ν:=SourceNormalizationExteriorC1.components tin τ (d q L n) (canonicalTags h 1 n)
  have hτ:=tau_pos q L n
  have htin:=BootstrapOutgoingPairGeometry.entry_mem hg hn hout
  have hafter:tin≤t:=le_add_of_nonneg_right (mul_nonneg hτ.le hσ.1)
  have ht:t∈Icc (0:ℝ) H:=⟨htin.1.trans hafter,
    (add_le_add_right (mul_le_mul_of_nonneg_left hσ.2 hτ.le) tin).trans hend⟩
  have he:t/τ=age:=by dsimp only [t,time,age]; field_simp [show τ≠0 from hτ.ne']
  have hage:0≤age:=he ▸ div_nonneg ht.1 hτ.le
  have hcap:= (hg.2.2.choose_spec.2.1.2.2 1 n hn t ht).1
  change t/τ≤_ at hcap
  rw [he] at hcap
  have hr:=hsmall η (hL.2 n).1 (hL.2 n).2.1 age hage hcap
  have hpol:0≤SupportScale.polynomialRadius η age:=
    mul_nonneg (Real.rpow_nonneg (hL.2 n).1.le _) (Real.rpow_nonneg (add_nonneg zero_le_one hage) _)
  have hcoeff:2*C.Cpair≤4*C.Cpair:=by linarith
  have hst:inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=⟨rfl,tin,hafter,hout⟩
  have each (i:Fin 4):=normalized_at hg 1 hn ht .pair hst i
  have hvar (i:Fin 4):variance (ν i σ)≤(2*C.Cpair)*η^2:=(each i).2.1
  refine ⟨(Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hvar i)).trans_eq (by simp [η];ring),fun i=>?_⟩
  obtain ⟨_,_,hI,h0,h24,hcar,hscale⟩:=each i
  change BootstrapPatchQuantity.moment24 (ν i σ)≤(2*C.Cpair)*(η*(1+t/τ))^8 at h24
  change ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall _ ((d q L n)*((2*C.Cpair)*
    SupportScale.polynomialRadius η (t/τ)))→_ at hcar
  rw [he] at h24 hcar
  have hrad:=mul_le_mul_of_nonneg_right hcoeff hpol
  have hnorm:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (ν i σ))
      (4*C.Cpair*SupportScale.polynomialRadius η age)→ν i σ y=0 :=
    ((hscale _).mp hcar).mono fun _ hy ho=>hy (fun hi=>ho (Metric.closedBall_subset_closedBall hrad hi))
  have hhalf:=hnorm.mono fun _ hy (ho:_∉Metric.closedBall _ (Rcore/2))=>
    hy (fun hi=>ho (Metric.closedBall_subset_closedBall hr.le hi))
  refine ⟨hI,h0,?_,hnorm,hr,hhalf,(hscale _).mpr hhalf⟩
  change BootstrapPatchQuantity.moment24 (ν i σ)≤4*C.Cpair*(η*(1+tin/τ+σ))^8
  simpa only [age,←add_assoc] using h24.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end EulerLean.Patch.BootstrapDonorMaterial
