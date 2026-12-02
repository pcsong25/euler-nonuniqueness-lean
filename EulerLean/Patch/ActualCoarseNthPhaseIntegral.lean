import EulerLean.Patch.ActualCoarseUpperPhaseIntegral
import EulerLean.Patch.HierarchyNthSourceAbsoluteGradientC1
import EulerLean.Patch.HierarchyNthSourceQuantityRegularityC1
import EulerLean.Vortex.SourceConfigurationDifference

/-! Source48,(5.13): the actual index-n phase field at a larger receiver.
The source p_n^3 coefficient and both original variance stops are retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseNthPhaseIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1
open WeightedWienerSpace CircularMultiplier
open scoped ENNReal Topology

/-- Same original physical time and the true unsigned observing mean. -/
def centeredNth (q L : ℝ) (n j : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (z : Plane) : Plane :=
  let c := HierarchyNthSourceGradientClock.mean (fun i => μ j i t)
  let H := HierarchyVelocitySplitting.configuration q L strength (fun k i => μ k i t) n
  (tau q L n/d q L j) • (H (c+d q L j • z)-H c)

/-- Triggered1-minus-quiet0 in the ORIGINAL index-n clock. -/
def phaseRate (q L : ℝ) (n j : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (p : Fin 2 → FullChartSmooth.Parameters) (t : ℝ) : ℝ :=
  SourcePhaseProjection.projected (p 1) (centeredNth q L n j (μ 1) t)-
  SourcePhaseProjection.projected (p 0) (centeredNth q L n j (μ 0) t)

private theorem phase_smul (p : FullChartSmooth.Parameters) (a : ℝ) (H : Plane → Plane) :
    SourcePhaseProjection.projected p (a • H)=a*SourcePhaseProjection.projected p H := by
  unfold SourcePhaseProjection.projected
  rw [show (fun i => (a • H) (FullChartSmooth.inverseConfiguration p i))=
    a • (fun i => H (FullChartSmooth.inverseConfiguration p i)) from rfl,map_smul]
  exact SourcePhaseProjection.angular_smul _ _ _

/-- Genuine weighted first integrals precede the native tau_n/tau_j identity.
The source field, physical time and original density means are unchanged. -/
theorem native_identity (q L : ℝ) (n j : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (p : Fin 2 → FullChartSmooth.Parameters) (t : ℝ)
    (b : Fin 2 → Fin 4 → Plane) (r : Fin 2 → Fin 4 → ℝ)
    (hTop : ∀ h i, MemLp (μ h j i t) ⊤ volume)
    (hCarrier : ∀ h i, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b h i) (r h i) → μ h j i t x=0) :
    (∀ h i, Integrable (fun x : Plane => μ h j i t x • x) volume ∧
      Integrable (fun x : Plane => density (d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (d q L j) 1 (μ h j i t))=(d q L j)⁻¹ • center (μ h j i t)) ∧
    let m := fun h => SourceRigidResidual.mean (fun i => center (density (d q L j) 1 (μ h j i t)))
    let H := fun h s x => HierarchyVelocitySplitting.configuration q L strength (fun k i => μ h k i s) n x
    phaseRate q L n j μ p t=(tau q L n/tau q L j)*
      (SourcePhaseProjection.projected (p 1) (HierarchyNormalizedRemoteSplit.centered 0 (tau q L j) (d q L j) (H 1) (t/tau q L j) (m 1))-
       SourcePhaseProjection.projected (p 0) (HierarchyNormalizedRemoteSplit.centered 0 (tau q L j) (d q L j) (H 0) (t/tau q L j) (m 0))) := by
  have hMom (h : Fin 2) (i : Fin 4) := SourceProbabilityMoments.centroid (d_pos q L j) (hTop h i) (hCarrier h i)
  refine ⟨hMom,?_⟩
  dsimp only
  let dj := d q L j
  let τj := tau q L j
  have hdj : 0 < dj := d_pos q L j
  have hτj : 0 < τj := tau_pos q L j
  let c := fun h => HierarchyNthSourceGradientClock.mean (fun i => μ h j i t)
  let m := fun h => SourceRigidResidual.mean (fun i => center (density dj 1 (μ h j i t)))
  let H := fun h s x => HierarchyVelocitySplitting.configuration q L strength (fun k i => μ h k i s) n x
  have hMean (h : Fin 2) : m h=dj⁻¹ • c h := by
    simp only [m,c,SourceRigidResidual.mean,Vortex.centroid,HierarchyNthSourceGradientClock.mean,
      dj,(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2,
      Fin.sum_univ_four,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    ring
  have hTime : time 0 τj (t/τj)=t := by rw [time,zero_add,mul_div_cancel₀ _ (tau_pos q L j).ne']
  have hField (h : Fin 2) : centeredNth q L n j (μ h) t=
      (tau q L n/τj) • HierarchyNormalizedRemoteSplit.centered 0 τj dj (H h) (t/τj) (m h) := by
    funext z
    simp only [centeredNth,Pi.smul_apply,HierarchyNormalizedRemoteSplit.centered,hTime,hMean,
      smul_smul,mul_inv_cancel₀ hdj.ne',one_smul]
    change (tau q L n/dj) • (_-_)=((tau q L n/τj)*(τj/dj)) • (_-_)
    congr 1
    field_simp [hτj.ne',hdj.ne']
  unfold phaseRate
  rw [hField 1,hField 0,phase_smul,phase_smul]
  ring

private theorem centered_jet {d τ : ℝ} (hd : 0 < d) (H : Plane → Plane) (c z : Plane)
    (hH : DifferentiableAt ℝ H (c+d • z)) :
    HasFDerivAt (fun y : Plane => (τ/d) • (H (c+d • y)-H c))
      (τ • fderiv ℝ H (c+d • z)) z := by
  have hA : HasFDerivAt (fun y : Plane => c+d • y) (d • ContinuousLinearMap.id ℝ Plane) z :=
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add c
  have hh := ((hH.hasFDerivAt.comp z hA).sub_const (H c)).const_smul (τ/d)
  convert! hh using 1
  ext v
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']

/-- Only actual first-moment scaling and the SAME source chart are used. -/
private theorem shape_payment {q L : ℝ} {n : ℕ} {Cy : ℝ}
    (hCy : ∀ p r : FullChartSmooth.Parameters, p.1 ∈ smallSaddleBox → r.1 ∈ smallSaddleBox →
      ‖p.2.2‖ ≤ 1/16 → ‖r.2.2‖ ≤ 1/16 →
      ‖FullChartSmooth.inverseConfiguration p-FullChartSmooth.inverseConfiguration r‖ ≤ Cy*‖p-r‖)
    (ρ : Fin 2 → Fin 4 → Plane → ℝ) (p : Fin 2 → FullChartSmooth.Parameters)
    (hMom : ∀ h i, center (density (d q L n) 1 (ρ h i))=(d q L n)⁻¹ • center (ρ h i))
    (hp : ∀ h, (p h).1 ∈ smallSaddleBox) (hξ : ∀ h, ‖(p h).2.2‖ ≤ 1/16)
    (hChart : ∀ h, CenteredChart.axesCLM (fun i => center (density (d q L n) 1 (ρ h i)))=
      FullChartSmooth.inverseTuple (p h)) :
    HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1) ≤ 4*Cy*‖p 1-p 0‖ := by
  let dn := d q L n
  let b := fun h i => center (ρ h i)
  let c := fun h => HierarchyNthSourceGradientClock.mean (ρ h)
  let y := fun h i => center (density dn 1 (ρ h i))
  let m := fun h => SourceRigidResidual.mean (y h)
  have hMean (h : Fin 2) : m h=dn⁻¹ • c h := by
    simp only [m,c,SourceRigidResidual.mean,Vortex.centroid,HierarchyNthSourceGradientClock.mean,
      y,dn,hMom,Fin.sum_univ_four,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    ring
  have hY (h : Fin 2) (i : Fin 4) : dn⁻¹ • (b h i-c h)=FullChartSmooth.inverseConfiguration (p h) i := by
    have hr := congrFun (OffsetErrors.configuration_reconstruction (y h)) i
    rw [hChart h] at hr
    change m h+FullChartSmooth.inverseConfiguration (p h) i=y h i at hr
    rw [smul_sub,←hMean h]
    change dn⁻¹ • center (ρ h i)-m h=_
    rw [←hMom h i]
    exact (sub_eq_iff_eq_add.mpr (hr.symm.trans (add_comm _ _)))
  have hQ : HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)=
      ∑ i : Fin 4, ‖FullChartSmooth.inverseConfiguration (p 1) i-FullChartSmooth.inverseConfiguration (p 0) i‖ := by
    unfold HierarchyNthSourceGradientClock.shapeDifference
    change (∑ i : Fin 4, ‖(b 0 i-c 0)-(b 1 i-c 1)‖)/dn=_
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [←hY 1 i,←hY 0 i,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (d_pos q L n).le)]
    rw [norm_sub_rev]
    exact (inv_mul_eq_div _ _).symm
  have hNorm := hCy (p 1) (p 0) (hp 1) (hp 0) (hξ 1) (hξ 0)
  rw [hQ]
  calc
    _ ≤ ∑ _i : Fin 4, Cy*‖p 1-p 0‖ := Finset.sum_le_sum fun i _ =>
      (norm_le_pi_norm (FullChartSmooth.inverseConfiguration (p 1)-FullChartSmooth.inverseConfiguration (p 0)) i).trans hNorm
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring

/-- Static constants precede all scales, histories, query times and phases.
The nth-source variance price is derived from BOTH physical variance stops. -/
theorem exists_constants : ∃ Cp > 0, ∃ Cy ≥ 1,
    ∀ {q L δ C T t : ℝ} {n j : ℕ}, 3 ≤ q → Real.log 8 ≤ L →
    Real.log 2 ≤ 3*alpha q*L → 0 < δ → δ ≤ 1/64 → 0 ≤ C → j < n → 0 < T → t ∈ Icc (0:ℝ) T →
    ∀ {Ω : Fin 2 → ℝ → Plane → ℝ} {X Y : Fin 2 → ℝ → Plane → Plane},
    (∀ h, Flow.IsInvertibleRegularLagrangianFlowOn T (fun s => canonicalVelocity (Ω h s)) (X h) (Y h)) →
    ∀ (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → ℕ → Fin 4 → Plane → ℝ),
    (∀ h k i, Flow.ExactTransportOn T (μ h k i) (μ₀ h k i) (X h)) →
    (∀ h k, k ≤ n → ∀ i, MemLp (μ₀ h k i) 1 volume) → (∀ h k, k ≤ n → ∀ i, MemLp (μ₀ h k i) ⊤ volume) →
    (∀ h k, k ≤ n → ∀ i, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ h k i y) →
    (∀ h k, k ≤ n → ∀ i, (∫ y : Plane, μ₀ h k i y)=1) →
    ∀ Z : Fin 2 → Plane,
    (∀ h k, k ≤ n → ∀ i, ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (Z h+(R L k:Plane)) (δ*R L k) → μ h k i t y=0) →
    2*d q L j ≤ δ*R L j →
    (∀ h, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*C*(a q L n)^2) →
    ∀ p pn : Fin 2 → FullChartSmooth.Parameters,
    (∀ h, (p h).1 ∈ smallSaddleBox) → (∀ h, ‖(p h).2.2‖ ≤ 1/16) →
    (∀ h, (pn h).1 ∈ smallSaddleBox) → (∀ h, ‖(pn h).2.2‖ ≤ 1/16) →
    (∀ h, CenteredChart.axesCLM (fun i => center (density (d q L n) 1 (μ h n i t)))=FullChartSmooth.inverseTuple (pn h)) →
    let c := fun h k => HierarchyNthSourceGradientClock.mean (fun i => μ h k i t)
    let P := HierarchyNthSourceGradientClock.positionDifference L j (fun i => μ 0 n i t) (fun i => μ 1 n i t) (c 0 j) (c 1 j)
    |phaseRate q L n j μ p t| ≤ Cp*(64*(tau q L n*h L^beta q)*‖p 1-p 0‖+
      256*(tau q L n*h L^beta q)*P+64*Cy*positionRatio q L n^3*‖pn 1-pn 0‖+22528*C*(eta q L n)^2) := by
  obtain ⟨Cp,hCp,hProj⟩ := SourcePhaseProjection.exists_bound
  obtain ⟨Cy,hCy,hConfig⟩ := SourceConfigurationDifference.exists_bound
  refine ⟨Cp,hCp,Cy,hCy,?_⟩
  intro q L δ C T t n j hq hL hScale hδ hδmax hC hjn hT ht Ω X Y hFlow μ μ₀ hTr h1 hTop hPos hMass Z hMacro hSize hVar p pn hp hξ hpn hξn hChart
  dsimp only
  let τ := tau q L n
  let dj := d q L j
  let ρ := fun h i => μ h n i t
  let c := fun h k => HierarchyNthSourceGradientClock.mean (fun i => μ h k i t)
  let H := fun h => HierarchyVelocitySplitting.configuration q L strength (fun k i => μ h k i t) n
  let F := fun h => centeredNth q L n j (μ h) t
  let P := HierarchyNthSourceGradientClock.positionDifference L j (ρ 0) (ρ 1) (c 0 j) (c 1 j)
  let Q := HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)
  let V := HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  let A := τ*h L^beta q
  have hτ : 0 < τ := tau_pos q L n
  have hdj : 0 < dj := d_pos q L j
  have hNow (h : Fin 2) (k : ℕ) (hk : k ≤ n) (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties hT
    (hFlow h) (hTr h k i) (h1 h k hk i) (hTop h k hk i) (hPos h k hk i) (hMass h k hk i) ht
  have hCent (h : Fin 2) (i : Fin 4) : center (μ h j i t) ∈ Metric.closedBall (Z h+(R L j:Plane)) (δ*R L j) :=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow h j hjn.le i).1 (hNow h j hjn.le i).2.1
      (hNow h j hjn.le i).2.2.1 (hNow h j hjn.le i).2.2.2 (mul_nonneg hδ.le (R_pos L j).le) (hMacro h j hjn.le i)).2.2
  have hMean (h : Fin 2) : c h j ∈ Metric.closedBall (Z h+(R L j:Plane)) (δ*R L j) := by
    have hh := NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i => center (μ h j i t)) (hCent h)
    convert! hh using 1
    simp only [c,HierarchyNthSourceGradientClock.mean,Vortex.centroid,
      Fin.sum_univ_four,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    exact inv_mul_eq_div _ _
  have hObs (h : Fin 2) (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) :
      c h j+dj • z ∈ Metric.closedBall (Z h+(R L j:Plane)) (2*δ*R L j) := by
    have hzN : ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    apply Metric.mem_closedBall.mpr
    calc
      _ ≤ dist (c h j+dj • z) (c h j)+dist (c h j) (Z h+(R L j:Plane)) := dist_triangle _ _ _
      _ ≤ 2*dj+δ*R L j := add_le_add (by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hdj.le]
        exact (mul_le_mul_of_nonneg_left hzN hdj.le).trans_eq (mul_comm _ _)) (Metric.mem_closedBall.mp (hMean h))
      _ ≤ _ := by dsimp only [dj] at *;linarith only [hSize]
  have hRaw (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) :=
    HierarchyNthSourceGradientClock.at_time hq hL hScale hδ hδmax hjn hFlow
      (fun h => μ h n) (fun h => μ₀ h n) (fun h => hTr h n) (fun h => h1 h n le_rfl)
      (fun h => hTop h n le_rfl) (fun h => hPos h n le_rfl) (fun h => hMass h n le_rfl) t ht Z
      (fun h => c h j+dj • z) (fun h => hMacro h n le_rfl) (fun h => hObs h z hz)
  have hMom (h : Fin 2) (i : Fin 4) := SourceProbabilityMoments.centroid (d_pos q L n)
    (hNow h n le_rfl i).2.1 (hMacro h n le_rfl i)
  have hQ : Q ≤ 4*Cy*‖pn 1-pn 0‖ := shape_payment hConfig ρ pn (fun h i => (hMom h i).2.2) hpn hξn hChart
  have hV : V ≤ 16*C := by
    unfold V HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    dsimp only [ρ]
    nlinarith only [hVar 0,hVar 1]
  let D := 256*A*P+64*Cy*positionRatio q L n^3*‖pn 1-pn 0‖+22528*C*(eta q L n)^2
  have hFD (h : Fin 2) (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) : DifferentiableAt ℝ (H h) (c h j+dj • z) := by
    have hh := (hRaw z hz).1
    fin_cases h
    · exact hh.2.1.differentiableAt
    · exact hh.2.2.1.differentiableAt
  have hJet (h : Fin 2) (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) :
      HasFDerivAt (F h) (τ • fderiv ℝ (H h) (c h j+dj • z)) z :=
    centered_jet (τ:=τ) hdj (H h) (c h j) z (hFD h z hz)
  have hAbs (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) : ‖fderiv ℝ (F 0) z‖ ≤ 64*A := by
    rw [(hJet 0 z hz).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
    exact (HierarchyNthSourceAbsoluteGradientC1.at_point hq hL hScale hδ.le hδmax hjn
      (fun i => μ 0 n i t) (Z 0) (c 0 j+dj • z) (fun i => memLp_one_iff_integrable.mp (hNow 0 n le_rfl i).1)
      (fun i => (hNow 0 n le_rfl i).2.2.1) (fun i => (hNow 0 n le_rfl i).2.2.2) (hMacro 0 n le_rfl) (hObs 0 z hz)).2.2
  have hDiff (z : Plane) (hz : z ∈ Metric.closedBall (0:Plane) 2) : ‖fderiv ℝ (F 0-F 1) z‖ ≤ D := by
    rw [((hJet 0 z hz).sub (hJet 1 z hz)).fderiv,←smul_sub,norm_smul,Real.norm_of_nonneg hτ.le]
    have hP : HierarchyNthSourceGradientClock.positionDifference L j (ρ 0) (ρ 1)
        (c 0 j+dj • z) (c 1 j+dj • z)=P := by
      unfold HierarchyNthSourceGradientClock.positionDifference P
      congr 2
      abel
    have hh := (hRaw z hz).2
    rw [hP] at hh
    have hH (h : Fin 2) : HierarchyVelocitySplitting.configuration q L strength (fun _ i => ρ h i) n=H h := by
      funext x
      rfl
    rw [hH 0,hH 1] at hh
    have hh' : τ*‖fderiv ℝ (H 0) (c 0 j+dj • z)-fderiv ℝ (H 1) (c 1 j+dj • z)‖ ≤
        256*A*P+16*positionRatio q L n^3*Q+1408*(eta q L n)^2*V := by
      simpa only [A,τ,Q,V,ρ,mul_assoc] using hh
    have hRatio : 0 ≤ 16*positionRatio q L n^3 := mul_nonneg (by norm_num) (pow_nonneg (positionRatio_pos q L n).le _)
    exact hh'.trans (add_le_add (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hQ hRatio).trans_eq (by ring)))
      ((mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 1408*(eta q L n)^2)).trans_eq (by ring)))
  have hP := hProj (p 0) (p 1) (F 0) (F 1) (64*A) D (hp 0) (hp 1) (hξ 0) (hξ 1)
    (fun z hz => (hJet 0 z hz).differentiableAt) hAbs
    (fun z hz => ((hJet 0 z hz).sub (hJet 1 z hz)).differentiableAt) hDiff
  change |SourcePhaseProjection.projected (p 1) (F 1)-SourcePhaseProjection.projected (p 0) (F 0)| ≤ _
  rw [abs_sub_comm,norm_sub_rev]
  exact hP.trans_eq (by dsimp only [D,A,τ];ring)

/-- Actual mean-aligned source displacement, with no observer offset. -/
def centerError (L : ℝ) (n j : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  HierarchyNthSourceGradientClock.positionDifference L j (fun i => μ 0 n i t) (fun i => μ 1 n i t)
    (HierarchyNthSourceGradientClock.mean (fun i => μ 0 j i t))
    (HierarchyNthSourceGradientClock.mean (fun i => μ 1 j i t))

/-- The source's genuine mean-aligned coordinate, exactly, at original t. -/
theorem centerError_eq (L : ℝ) (n j : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    centerError L n j μ t=‖HierarchyAlignedPositions.alignedCenterDifference L
      (fun h k i => center (μ h k i t)) n j‖ := by
  let b := fun h k i => center (μ h k i t)
  have hm (h : Fin 2) (k : ℕ) : HierarchyNthSourceGradientClock.mean (fun i => μ h k i t)=
      HierarchyAlignedPositions.center b h k := by
    simp only [HierarchyNthSourceGradientClock.mean,HierarchyAlignedPositions.center,
      SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_ofNat,b]
    exact inv_mul_eq_div _ _
  unfold centerError HierarchyNthSourceGradientClock.positionDifference
  rw [hm 0 n,hm 1 n,hm 0 j,hm 1 j]
  change ‖(HierarchyAlignedPositions.center b 0 j-HierarchyAlignedPositions.center b 0 n)-
    (HierarchyAlignedPositions.center b 1 j-HierarchyAlignedPositions.center b 1 n)‖/R L j=
    ‖(R L j)⁻¹ • (HierarchyAlignedPositions.centerDifference b j-HierarchyAlignedPositions.centerDifference b n)‖
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (R_pos L j).le),inv_mul_eq_div]
  congr 2
  unfold HierarchyAlignedPositions.centerDifference
  abel

/-- Literal source(5.13) price after genuine variance payment. -/
def price (q L C Cp Cy : ℝ) (n j : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (p pn : Fin 2 → FullChartSmooth.Parameters) (t : ℝ) : ℝ :=
  Cp*(64*(tau q L n*h L^beta q)*‖p 1-p 0‖+
    256*(tau q L n*h L^beta q)*centerError L n j μ t+
    64*Cy*positionRatio q L n^3*‖pn 1-pn 0‖+22528*C*(eta q L n)^2)

/-- The actual graph/coordinate maximum pays BOTH coarse terms. The fine
chart difference retains the source p_n^3 coefficient, and the variance
price remains explicit. No graph or comparison conclusion is assumed. -/
theorem price_le_maximum {q L C Cp Cy κ Λ : ℝ} (hCp : 0 ≤ Cp) {n : ℕ}
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) (j : Fin n) (t : ℝ) :
    price q L C Cp Cy n j μ
      (fun h => actualParameters q L (μ h) j (Φ j.castSucc h) t)
      (fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t) t ≤
    Cp*(320*(tau q L n*h L^beta q)*coordinateMaximum q L κ Λ μ n Φ G t+
      64*Cy*positionRatio q L n^3*‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖+22528*C*(eta q L n)^2) := by
  let b := fun h k i => center (μ h k i t)
  let D := fun (k : Fin n) i => wienerNorm (κ/2-Λ*(t/tau q L k)) 1
    (coefficients (weight (κ/4) 1) (G k i 0 ((t/tau q L k)/(eta q L k)^2)-G k i 1 ((t/tau q L k)/(eta q L k)^2)))
  let row := fun k : Fin n => max (Real.toNNReal ‖HierarchyAlignedPositions.alignedCenterDifference L b n k‖)
    (max (Real.toNNReal ‖actualParameters q L (μ 1) k (Φ k.castSucc 1) t-
      actualParameters q L (μ 0) k (Φ k.castSucc 0) t‖)
      ((Finset.univ : Finset (Fin 4)).sup (fun i => Real.toNNReal (D k i))))
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  have hRow : row j ≤ (Finset.univ : Finset (Fin n)).sup row := Finset.le_sup (Finset.mem_univ j)
  have hCenter : centerError L n j μ t ≤ E := by
    rw [centerError_eq]
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans hRow))
  have hParameter : ‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
      actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖ ≤ E :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
      ((le_max_left _ _).trans ((le_max_right _ _).trans hRow)))
  have hA : 0 ≤ tau q L n*h L^beta q := mul_nonneg (tau_pos q L n).le (Real.rpow_pos_of_pos (h_pos L) _).le
  apply mul_le_mul_of_nonneg_left _ hCp
  have hh := add_le_add (mul_le_mul_of_nonneg_left hParameter (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hA))
    (mul_le_mul_of_nonneg_left hCenter (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) hA))
  exact (add_le_add (add_le_add hh le_rfl) le_rfl).trans_eq (by dsimp only [E];ring)

/-- The true angular formula is continuous on every supplied genuine chart.
This API was previously private to the upper-tail integral proof. -/
theorem continuous_phase {S : ℝ} {p : ℝ → FullChartSmooth.Parameters}
    (hp : ContinuousOn p (Icc (0:ℝ) S)) (hBox : ∀ t ∈ Icc (0:ℝ) S, (p t).1 ∈ smallSaddleBox)
    {H : ℝ → Plane → Plane}
    (hH : ContinuousOn (fun z : ℝ × Plane => H z.1 z.2) (Icc (0:ℝ) S ×ˢ univ)) :
    ContinuousOn (fun t => SourcePhaseProjection.projected (p t) (H t)) (Icc (0:ℝ) S) := by
  have hTuple : ContinuousOn (fun t => FullChartSmooth.inverseTuple (p t)) (Icc (0:ℝ) S) := by
    intro t ht
    exact (FullChartSmooth.contDiffAt_inverseTuple (p t)
      ⟨smallSaddleBox_subset_inverseSaddleDomain (hBox t ht),mem_univ _⟩).continuousAt.comp_continuousWithinAt (hp t ht)
  have hConfig : ContinuousOn (fun t => FullChartSmooth.inverseConfiguration (p t)) (Icc (0:ℝ) S) := by
    intro t ht
    exact (FullChartSmooth.contDiffAt_inverseConfiguration (p t)
      ⟨smallSaddleBox_subset_inverseSaddleDomain (hBox t ht),mem_univ _⟩).continuousAt.comp_continuousWithinAt (hp t ht)
  have hEval (i : Fin 4) : ContinuousOn (fun t => H t (FullChartSmooth.inverseConfiguration (p t) i)) (Icc (0:ℝ) S) :=
    hH.comp (continuousOn_id.prodMk ((continuous_apply i).comp_continuousOn hConfig)) (fun t ht => ⟨ht,mem_univ _⟩)
  have hAxes : ContinuousOn (fun t => CenteredChart.axesCLM (fun i => H t (FullChartSmooth.inverseConfiguration (p t) i)))
      (Icc (0:ℝ) S) := CenteredChart.axesCLM.continuous.comp_continuousOn (continuousOn_pi.mpr hEval)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
      (FullChartSmooth.inverseTuple (p t)).1.1 ≠ 0 ∧ (FullChartSmooth.inverseTuple (p t)).1.2 ≠ 0 := by
    have hθ : |(p t).2.1-(p t).2.1| ≤ Real.pi/8 := by simp only [sub_self,abs_zero]; positivity
    exact LocalChart.physical_nonzero (p t).2.1 _
      (LocalChart.inverseTuple_mem_physicalDomain (p t).2.1 (p t)
        (LocalChart.source_box_mem_parameterDomain (p t).2.1 (p t) (hBox t ht) hθ))
  change ContinuousOn (fun t => (((CenteredChart.axesCLM (fun i => H t (FullChartSmooth.inverseConfiguration (p t) i))).1.1 /
    (FullChartSmooth.inverseTuple (p t)).1.1).im+
    ((CenteredChart.axesCLM (fun i => H t (FullChartSmooth.inverseConfiguration (p t) i))).1.2 /
    (FullChartSmooth.inverseTuple (p t)).1.2).im)/2) _
  exact ((Complex.continuous_im.comp_continuousOn (hAxes.fst.fst.div hTuple.fst.fst (fun t ht => (hz t ht).1))).add
    (Complex.continuous_im.comp_continuousOn (hAxes.fst.snd.div hTuple.fst.snd (fun t ht => (hz t ht).2)))).div_const 2


private theorem nth_continuous {T : ℝ} (hT : 0 ≤ T) (q L : ℝ) (n : ℕ)
    {v X Y : ℝ → Plane → Plane} (hFlow : Flow.IsInvertibleRegularLagrangianFlowOn T v X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ i, Flow.ExactTransportOn T (μ n i) (μ₀ n i) X)
    (h1 : ∀ i, MemLp (μ₀ n i) 1 volume) (hTop : ∀ i, MemLp (μ₀ n i) ⊤ volume) :
    ContinuousOn (fun z : ℝ × Plane =>
      HierarchyVelocitySplitting.configuration q L strength (fun k i => μ k i z.1) n z.2)
      (Icc (0:ℝ) T ×ˢ univ) := by
  have hTag (i : Fin 4) : ContinuousOn (fun z : ℝ × Plane => canonicalVelocity (μ n i z.1) z.2)
      (Icc (0:ℝ) T ×ˢ univ) := by
    have hh := TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT
      (fun _ => 1) (μ:=fun _ => μ n i) (μ₀:=fun _ => μ₀ n i) hFlow
      (fun _ => hTr i) (fun _ => h1 i) (fun _ => hTop i)
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1:ℝ)) (fun _ => μ n i)=μ n i := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    simpa only [he] using hh.1
  exact continuousOn_finsetSum _ (fun i (_ : i ∈ Finset.univ) => (hTag i).const_smul (Gamma q L n*strength i))

/-- On the SAME original histories, actual parameter paths and finite fields
are C0 before L1 and integration. Every closed event prefix, including zero,
retains original time te+tau_n*s and the literal p_n^3/eta_n² prices. -/
theorem exists_integral_constants : ∃ Cp > 0, ∃ Cy ≥ 1,
    ∀ {q L δ C T te S : ℝ} {n : ℕ}, 3 ≤ q → Real.log 8 ≤ L →
    Real.log 2 ≤ 3*alpha q*L → 0 < δ → δ ≤ 1/64 → 0 ≤ C → 0 < T →
    0 ≤ te → 0 ≤ S → te+tau q L n*S ≤ T →
    ∀ {Ω : Fin 2 → ℝ → Plane → ℝ} {Ω₀ : Fin 2 → Plane → ℝ} {X Y : Fin 2 → ℝ → Plane → Plane},
    (∀ h, Flow.IsInvertibleRegularLagrangianFlowOn T (fun s => canonicalVelocity (Ω h s)) (X h) (Y h)) →
    (∀ h, Flow.ExactTransportOn T (Ω h) (Ω₀ h) (X h)) →
    (∀ h, MemLp (Ω₀ h) 1 volume) → (∀ h, MemLp (Ω₀ h) ⊤ volume) →
    ∀ (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → ℕ → Fin 4 → Plane → ℝ),
    (∀ h k i, Flow.ExactTransportOn T (μ h k i) (μ₀ h k i) (X h)) →
    (∀ h k, k ≤ n → ∀ i, MemLp (μ₀ h k i) 1 volume ∧ MemLp (μ₀ h k i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ h k i y) ∧ (∫ y : Plane, μ₀ h k i y)=1 ∧
      HasCompactSupport (μ₀ h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
        (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) →
    ∀ (Z : Fin 2 → ℝ → Plane) (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ),
    (∀ t ∈ Icc (0:ℝ) T, ∀ h k, k ≤ n → ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z h t+(R L k:Plane)) (δ*R L k) → μ h k i t y=0) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ h, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*C*(a q L n)^2) →
    HierarchyQuietSelectedCommonProjectionsC1.ClosedParameterData q L T n μ Φ →
    (∀ t ∈ Icc (0:ℝ) T, ∀ k : Fin (n+1), ∀ h,
      let p := actualParameters q L (μ h) k (Φ k h) t
      p.1 ∈ smallSaddleBox ∧ ‖p.2.2‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun i => center (density (d q L k) 1 (μ h k i t)))=FullChartSmooth.inverseTuple p) →
    ∀ j : Fin n, 2*d q L j ≤ δ*R L j →
    let p := fun h t => actualParameters q L (μ h) j (Φ j.castSucc h) t
    let pn := fun h t => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let f := time te (tau q L n)
    let F := fun s => phaseRate q L n j μ (fun h => p h (f s)) (f s)
    let B := fun s => price q L C Cp Cy n j μ (fun h => p h (f s)) (fun h => pn h (f s)) (f s)
    ContinuousOn F (Icc (0:ℝ) S) ∧ IntegrableOn F (Icc 0 S) ∧
    ContinuousOn B (Icc (0:ℝ) S) ∧ IntegrableOn B (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S, |F s| ≤ B s) ∧
    ∀ U ∈ Icc (0:ℝ) S, (|∫ s in 0..U, F s| ≤ ∫ s in 0..U, B s) ∧
      (∫ s in 0..U, B s)=Cp*(64*(tau q L n*h L^beta q)*(∫ s in 0..U, ‖p 1 (f s)-p 0 (f s)‖)+
        256*(tau q L n*h L^beta q)*(∫ s in 0..U, centerError L n j μ (f s))+
        64*Cy*positionRatio q L n^3*(∫ s in 0..U, ‖pn 1 (f s)-pn 0 (f s)‖)+22528*C*(eta q L n)^2*U) := by
  obtain ⟨Cp,hCp,Cy,hCy,hPoint⟩ := exists_constants
  refine ⟨Cp,hCp,Cy,hCy,?_⟩
  intro q L δ C T te S n hq hL hScale hδ hδmax hC hT hte hS hEnd Ω Ω₀ X Y hFlow hΩ hΩ1 hΩTop
    μ μ₀ hTr hProps Z Φ hMacro hVar hClosed hParam j hSize
  dsimp only
  let p := fun h t => actualParameters q L (μ h) j (Φ j.castSucc h) t
  let pn := fun h t => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let f := time te (tau q L n)
  have hf : Continuous f := by unfold f time;fun_prop
  have ht : MapsTo f (Icc (0:ℝ) S) (Icc 0 T) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
  have hCent (h : Fin 2) (k : ℕ) (hk : k ≤ n) (i : Fin 4) :
      ContinuousOn (fun t => center (μ h k i t)) (Icc (0:ℝ) T) :=
    (CanonicalCentroidC1.centroid_c1 hT (hFlow h) (hΩ h) (hΩ1 h) (hΩTop h) (hTr h k i)
      (memLp_one_iff_integrable.mp (hProps h k hk i).1) (hProps h k hk i).2.2.2.2.1
      (hProps h k hk i).2.2.2.2.2).2.1.continuousOn.mono Icc_subset_uIcc
  let c := fun h k t => HierarchyNthSourceGradientClock.mean (fun i => μ h k i t)
  have hc (h : Fin 2) (k : ℕ) (hk : k ≤ n) : ContinuousOn (c h k) (Icc (0:ℝ) T) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => hCent h k hk i)).const_smul (4:ℝ)⁻¹
  have hP (h : Fin 2) : ContinuousOn (p h) (Icc (0:ℝ) T) := ((hClosed j.castSucc).1 h).2
  have hPn (h : Fin 2) : ContinuousOn (pn h) (Icc (0:ℝ) T) := ((hClosed (Fin.last n)).1 h).2
  have hCenterError : ContinuousOn (centerError L n j μ) (Icc (0:ℝ) T) :=
    (((hc 0 j j.isLt.le).sub (hc 0 n le_rfl)).sub ((hc 1 j j.isLt.le).sub (hc 1 n le_rfl))).norm.div_const _
  have hHistory (h : Fin 2) : ContinuousOn (fun t => SourcePhaseProjection.projected (p h t)
      (centeredNth q L n j (μ h) t)) (Icc (0:ℝ) T) := by
    have hField := nth_continuous hT.le q L n (hFlow h) (μ h) (μ₀ h)
      (hTr h n) (fun i => (hProps h n le_rfl i).1) (fun i => (hProps h n le_rfl i).2.1)
    have hA : ContinuousOn (fun z : ℝ × Plane => (z.1,c h j z.1+d q L j • z.2))
        (Icc (0:ℝ) T ×ˢ univ) := continuousOn_fst.prodMk
      (((hc h j j.isLt.le).comp continuousOn_fst (fun _ hz => hz.1)).add (continuousOn_snd.const_smul (d q L j)))
    have hB : ContinuousOn (fun z : ℝ × Plane => (z.1,c h j z.1))
        (Icc (0:ℝ) T ×ˢ univ) := continuousOn_fst.prodMk
      ((hc h j j.isLt.le).comp continuousOn_fst (fun _ hz => hz.1))
    have hH : ContinuousOn (fun z : ℝ × Plane => centeredNth q L n j (μ h) z.1 z.2)
        (Icc (0:ℝ) T ×ˢ univ) :=
      ((hField.comp hA (fun _ hz => ⟨hz.1,mem_univ _⟩)).sub
        (hField.comp hB (fun _ hz => ⟨hz.1,mem_univ _⟩))).const_smul (tau q L n/d q L j)
    exact continuous_phase (hP h) (fun t htime => (hParam t htime j.castSucc h).1) hH
  let F := fun s => phaseRate q L n j μ (fun h => p h (f s)) (f s)
  let B := fun s => price q L C Cp Cy n j μ (fun h => p h (f s)) (fun h => pn h (f s)) (f s)
  have hFC : ContinuousOn F (Icc (0:ℝ) S) := ((hHistory 1).sub (hHistory 0)).comp hf.continuousOn ht
  have hPrice : ContinuousOn (fun t => price q L C Cp Cy n j μ (fun h => p h t) (fun h => pn h t) t)
      (Icc (0:ℝ) T) :=
    (((((hP 1).sub (hP 0)).norm.const_mul _).add (hCenterError.const_mul _)).add
      (((hPn 1).sub (hPn 0)).norm.const_mul _)).add continuousOn_const |>.const_mul Cp
  have hBC : ContinuousOn B (Icc (0:ℝ) S) := hPrice.comp hf.continuousOn ht
  have hBound (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : |F s| ≤ B s :=
    hPoint hq hL hScale hδ hδmax hC j.isLt hT (ht hs) hFlow μ μ₀ hTr
      (fun h k hk i => (hProps h k hk i).1) (fun h k hk i => (hProps h k hk i).2.1)
      (fun h k hk i => (hProps h k hk i).2.2.1) (fun h k hk i => (hProps h k hk i).2.2.2.1)
      (fun h => Z h (f s)) (hMacro _ (ht hs)) hSize (hVar _ (ht hs))
      (fun h => p h (f s)) (fun h => pn h (f s))
      (fun h => (hParam _ (ht hs) j.castSucc h).1) (fun h => (hParam _ (ht hs) j.castSucc h).2.1)
      (fun h => (hParam _ (ht hs) (Fin.last n) h).1) (fun h => (hParam _ (ht hs) (Fin.last n) h).2.1)
      (fun h => (hParam _ (ht hs) (Fin.last n) h).2.2)
  refine ⟨hFC,hFC.integrableOn_compact isCompact_Icc,hBC,hBC.integrableOn_compact isCompact_Icc,hBound,?_⟩
  intro U hU
  have hSub : Icc (0:ℝ) U ⊆ Icc 0 S := Icc_subset_Icc le_rfl hU.2
  have hFI : IntegrableOn (fun s => |F s|) (Icc (0:ℝ) U) := (hFC.mono hSub).abs.integrableOn_compact isCompact_Icc
  have hBI : IntegrableOn B (Icc (0:ℝ) U) := (hBC.mono hSub).integrableOn_compact isCompact_Icc
  refine ⟨(intervalIntegral.abs_integral_le_integral_abs hU.1).trans
    (intervalIntegral.integral_mono_on hU.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hU.1).mpr hFI)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hU.1).mpr hBI)
      (fun s hs => hBound s (hSub hs))),?_⟩
  let D1 := fun s => ‖p 1 (f s)-p 0 (f s)‖
  let D2 := fun s => centerError L n j μ (f s)
  let D3 := fun s => ‖pn 1 (f s)-pn 0 (f s)‖
  have hI1 : IntervalIntegrable D1 volume 0 U := (intervalIntegrable_iff_integrableOn_Icc_of_le hU.1).mpr
    (((((hP 1).sub (hP 0)).norm.comp hf.continuousOn ht).mono hSub).integrableOn_compact isCompact_Icc)
  have hI2 : IntervalIntegrable D2 volume 0 U := (intervalIntegrable_iff_integrableOn_Icc_of_le hU.1).mpr
    (((hCenterError.comp hf.continuousOn ht).mono hSub).integrableOn_compact isCompact_Icc)
  have hI3 : IntervalIntegrable D3 volume 0 U := (intervalIntegrable_iff_integrableOn_Icc_of_le hU.1).mpr
    (((((hPn 1).sub (hPn 0)).norm.comp hf.continuousOn ht).mono hSub).integrableOn_compact isCompact_Icc)
  change (∫ s in 0..U, Cp*(64*(tau q L n*h L^beta q)*D1 s+
    256*(tau q L n*h L^beta q)*D2 s+64*Cy*positionRatio q L n^3*D3 s+22528*C*(eta q L n)^2))=_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hI1.const_mul _).add (hI2.const_mul _)).add (hI3.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add ((hI1.const_mul _).add (hI2.const_mul _)) (hI3.const_mul _),
    intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  ring

end EulerLean.Patch.ActualCoarseNthPhaseIntegral
