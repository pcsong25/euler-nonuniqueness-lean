import EulerLean.Patch.BootstrapPairImpulseGeometry
import EulerLean.Patch.HierarchyAllIndexImpulseRemainderC1
import EulerLean.Patch.HierarchySignedImpulseNormalizationC1

/-! The genuine signed moment and its pair-grouped Taylor inequality,
including the coarsest index. The Hessian and the linear part are those
of the actual field of all other configurations in the finite solution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPairImpulseRate
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales GeneralPairs
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1 CorrectedEnergyStatic
open scoped ENNReal
variable {q L : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants} {B : BootstrapRegimeComparison.Constants}
variable {r : Reference} {h : Pair q L N hq} {H : ℝ}

def impulse (h : Pair q L N hq) (n : ℕ) : ℝ → Plane :=
  TransportMoment.centroid (ClusterVarianceDynamics.clusterVorticity
    (fun i => Gamma q L n*strength i) (canonicalTags h 1 n))

theorem physical_impulse (h : Pair q L N hq) (h3 : 3 ≤ q) {n : ℕ} (hn : n ≤ N) :
    AbsolutelyContinuousOnInterval (impulse h n) 0 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖offset q L n (tags h 1) t‖ = ‖impulse h n t‖/(2*Gamma q L n*d q L n) := by
  obtain ⟨hf,hw,ht⟩ := on_unit h h3 1
  have h₁ := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters 1) 1
  have hTop := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters 1) ⊤
  have hInit : SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters 1) =ᵐ[volume]
      HierarchyVelocitySplitting.density q L N strength (initial h 1) := EventuallyEq.of_eq (initial_partition h 1)
  refine ⟨(HierarchySignedImpulseDynamicsC1.at_index zero_lt_one hn hf hw h₁ hTop (canonicalTags h 1)
    (initial h 1) (fun k _ i => (ht k i).1) hInit (fun k _ i => (disk_properties h 1 k i).1 1)
    (fun k _ i => (disk_properties h 1 k i).1 ⊤) (fun i => (disk_properties h 1 n i).2.2.2)
    (fun i => (ht n i).2.1)).2.1,?_⟩
  intro s hs
  have hb := HierarchySignedImpulseNormalizationC1.at_time zero_lt_one hn hf hw h₁ hTop (canonicalTags h 1)
    (initial h 1) (fun k _ i => (ht k i).1) hInit (fun k _ i => (disk_properties h 1 k i).1 1)
    (fun k _ i => (disk_properties h 1 k i).1 ⊤) (fun i => (disk_properties h 1 n i).2.2.2)
    (fun i => (ht n i).2.1) s hs
  have he (i : Fin 4) : center (CanonicalSpatialRescaling.density (d q L n) 1 (canonicalTags h 1 n i s)) =
      center (CanonicalSpatialRescaling.density (d q L n) 1 (tags h 1 n i s)) := by
    rw [(hb.1 i).2.2,BootstrapFiniteSections.normalized_center h h3 1 n i hs]
    congr 1
    exact integral_congr_ae (((ht n i).2.2 s hs).mono fun x hx => congrArg (fun w : ℝ => w • x) hx)
  have hv := hb.2.2.2.2.2
  simpa only [offset,axes,impulse,he] using hv

theorem on_pair {n : ℕ} (hn : n ≤ N) {te t : ℝ} (hreg : Regime C B r h H)
    (hδ : C.δarc ≤ 1/128) (hcone : 4 ≤ C.c₀*C.Kout) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*alpha q*L) (hout : outgoing q L N n H C.hStar C.Rout (tags h) = some te)
    (ht : t ∈ Ioo te H) :
    HasDerivAt (impulse h n) (deriv (impulse h n) t) t ∧
      ‖deriv (impulse h n) t‖ ≤ 64*(Scales.h L)^beta q*‖impulse h n t‖+
        BootstrapPairImpulse.forcing q L C.Kout C.C₀ n := by
  have htime := (BootstrapPairImpulseGeometry.entry_offset hreg hn hout).1
  have hst := Ioo_subset_Icc_self ht
  have htH : t ∈ Icc 0 H := ⟨htime.1.trans ht.1.le,ht.2.le⟩
  have g := (BootstrapStageMaterial.geometry hreg hδ hcone 1 htH).2
  have hpair := BootstrapPairImpulseGeometry.pair_lengths hreg hδ hn hout hst
  obtain ⟨h3,_,_,_,hg,_⟩ := hreg
  have hloc := hg.2.1.1
  have hloc1 := hg.2.1.2.1.le
  have h₀ : t ∈ Ioo (0 : ℝ) 1 := ⟨htime.1.trans_lt ht.1,ht.2.trans_le hg.1.2⟩
  have hₜ := Ioo_subset_Icc_self h₀
  obtain ⟨hf,hw,htag⟩ := on_unit h h3 1
  let μ := canonicalTags h 1
  let b : Configuration := fun i => center (μ n i t)
  let c := SourceRigidResidual.mean b
  let Z := reference h 1 t
  let dₙ := d q L n
  let Γ := Gamma q L n
  let ℓ := C.C₀*(C.Kout*dₙ+Γ/dₙ)
  let F := HierarchyExteriorFiniteGradient.field q L N n strength (fun j i => μ j i t)
  let M := 256*((Scales.h L)^beta q*R L n^(nu q-3))
  have hd := d_pos q L n
  have hΓ := Gamma_pos q L n
  have hM : 0 ≤ M := by dsimp only [M]; positivity [h_pos L,R_pos L n]
  have he : b = BootstrapFinitePair.centers h 1 n t := by
    funext i
    exact integral_congr_ae (((htag n i).2.2 t hₜ).mono fun x hx => congrArg (fun w : ℝ => w • x) hx)
  rw [←he] at hpair
  have hm₁ : ‖m₁ b-c‖ = ‖GeneralPairs.q b‖/2 := by
    rw [show m₁ b-c=GeneralPairs.q b/2 by dsimp [m₁,m₂,GeneralPairs.q,c,SourceRigidResidual.mean,Vortex.centroid]; ring,norm_div]
    norm_num
  have hm₂ : ‖m₂ b-c‖ = ‖GeneralPairs.q b‖/2 := by
    rw [show m₂ b-c=-(GeneralPairs.q b/2) by dsimp [m₁,m₂,GeneralPairs.q,c,SourceRigidResidual.mean,Vortex.centroid]; ring,norm_neg,norm_div]
    norm_num
  have hNow (k : ℕ) (i : Fin 4) (p : ℝ≥0∞) : MemLp (μ k i t) p volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hf (htag k i).1 ((disk_properties h 1 k i).1 p) t hₜ).1
  have hPos (k : ℕ) (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ k i t x :=
    Eventually.of_forall fun x => (disk_properties h 1 k i).2.1 _
  have hMass (k : ℕ) (i : Fin 4) : (∫ x, μ k i t x) = 1 :=
    (ActiveTransportTransfer.properties_of_original_transport (hf.inverse_at t hₜ) ((htag k i).1 t hₜ)
      (memLp_one_iff_integrable.mp ((disk_properties h 1 k i).1 1))
      (Eventually.of_forall (disk_properties h 1 k i).2.1)).2.2.trans (disk_properties h 1 k i).2.2.1
  have ha := HierarchyAllIndexImpulseRemainderC1.at_time zero_lt_one h3 hL hloc hloc1 hn hf hw
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    μ (initial h 1) (fun k _ i => (htag k i).1) (EventuallyEq.of_eq (initial_partition h 1))
    (fun k _ i => (disk_properties h 1 k i).1 1) (fun k _ i => (disk_properties h 1 k i).1 ⊤)
    (fun k _ i => Eventually.of_forall (disk_properties h 1 k i).2.1) (fun k _ i => (disk_properties h 1 k i).2.2.1)
    (fun i => (disk_properties h 1 n i).2.2.2) (fun i => (htag n i).2.1) t h₀ Z g.coarse
  have hVar (i : Fin 4) : variance (μ n i t) ≤ dₙ^2 := by
    have hl := g.core n hn i
    have hr := mul_le_of_le_one_left hd.le (g.upper n hn)
    have hbound : ∀ᵐ x ∂(volume : Measure Plane), μ n i t x*‖x-b i‖^2 ≤ μ n i t x*dₙ^2 := by
      filter_upwards [hl,hPos n i] with x hx hp
      by_cases hball : x ∈ Metric.closedBall (b i) (Lemma42StageGeometry.allowance C h H 1 t n*dₙ/32)
      · rw [Metric.mem_closedBall,dist_eq_norm] at hball
        have hh : ‖x-b i‖ ≤ dₙ := by linarith only [hball,hr,hd]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hp
      · simp only [show μ n i t x=0 from hx hball,zero_mul,le_refl]
    have hi := integral_mono_ae (ha.1 i).2.2 ((memLp_one_iff_integrable.mp (hNow n i 1)).mul_const _) hbound
    simpa only [variance,integral_mul_const,hMass n i,one_mul] using hi
  have hs : (∑ i : Fin 4, variance (μ n i t)) ≤ 4*dₙ^2 := (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => hVar i)).trans_eq (by simp)
  have hcBall (i : Fin 4) : b i ∈ Metric.closedBall (Z+(R L n : Plane)) (C.δloc*R L n) :=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow n i 1) (hNow n i ⊤) (hPos n i) (hMass n i)
      (mul_pos hloc (R_pos L n)).le (g.coarse n hn i)).2.2
  have hc' : c ∈ Metric.closedBall (Z+(R L n : Plane)) (2*C.δloc*R L n) :=
    Metric.closedBall_subset_closedBall (by nlinarith only [mul_pos hloc (R_pos L n)]) (NeutralClusterVelocityTaylor.mean_mem_closedBall b hcBall)
  have hε (i : Fin 4) : |strength i|=1 := by fin_cases i <;> norm_num [strength]
  have hGrad := (HierarchyExteriorFiniteGradient.gradient_bound h3 hL hScale hloc.le hloc1 hn strength hε
    (fun k i => μ k i t) Z c (fun k _ i => memLp_one_iff_integrable.mp (hNow k i 1))
    (fun k _ i => hPos k i) (fun k _ i => hMass k i) g.coarse hc').2.2
  have hprod (u m : Plane) (hu : ‖u‖ ≤ 2*dₙ) (hm : ‖m-c‖=‖GeneralPairs.q b‖/2) :
      ‖u‖*(‖m-c‖+‖u‖) ≤ 2*dₙ*(ℓ/2+2*dₙ) := by
    rw [hm]
    exact mul_le_mul hu (add_le_add (div_le_div_of_nonneg_right hpair.1 (by norm_num)) hu)
      (by positivity) (by positivity [hd])
  have hsum := add_le_add (add_le_add (hprod _ _ hpair.2.1 hm₁) (hprod _ _ hpair.2.2 hm₂)) hs
  have hrem := ha.2.2
  change ‖deriv (impulse h n) t-fderiv ℝ F c (impulse h n t)‖ ≤
    (256*(Scales.h L)^beta q*R L n^(nu q-3))*Γ*_ at hrem
  have hForce : ‖deriv (impulse h n) t-fderiv ℝ F c (impulse h n t)‖ ≤ BootstrapPairImpulse.forcing q L C.Kout C.C₀ n := by
    rw [mul_assoc 256] at hrem
    apply (hrem.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hM hΓ.le))).trans_eq
    dsimp only [BootstrapPairImpulse.forcing,M,Γ,dₙ,ℓ]
    ring
  refine ⟨ha.2.1.differentiableAt.hasDerivAt,?_⟩
  have hop := (ContinuousLinearMap.le_opNorm (fderiv ℝ F c) (impulse h n t)).trans
    (mul_le_mul_of_nonneg_right hGrad (norm_nonneg _))
  exact (norm_le_norm_sub_add (deriv (impulse h n) t) (fderiv ℝ F c (impulse h n t))).trans
    ((add_le_add hForce hop).trans_eq (add_comm _ _))

end EulerLean.Patch.BootstrapPairImpulseRate
