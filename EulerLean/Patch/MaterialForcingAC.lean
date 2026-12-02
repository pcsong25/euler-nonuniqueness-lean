/-
Actual material disk-force continuity and coefficient AC, source PDF86--87.
Continuity follows from the genuine compact angular integral of the
smooth physical extension along the SAME continuous center path. The
local tube agreement and original integrable centroid identity transfer
it to the literal material forcing, including both closed endpoints.
True weighted derivative summability precedes the modewise bound; primary
mean-value calculus and endpoint continuity give Lipschitz/AC coefficients.
The original contour is only C1 on the OPEN interval. Its positively
corrected coefficients are AC on each genuine compact interior interval;
no endpoint contour jet, energy inequality, infinite Banach derivative
or uniform continuation is assumed or asserted.
-/
import EulerLean.Patch.WienerActualForcingCorrection
import EulerLean.Patch.RadialExteriorTimeContinuity
import EulerLean.Patch.RadialOsgoodBoundaryTransport

noncomputable section
namespace EulerLean.Patch.MaterialForcingAC
open Set Filter MeasureTheory Euler CircularMultiplier
open scoped Topology
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

theorem continuous_disk_coefficients {X:Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {a:X→ℝ} {c:X→Plane} (ha:Continuous a) (hc:Continuous c)
    {V:ℝ→Plane→Plane} (hV:Continuous (Function.uncurry V)) {η:ℝ} (hη:0<η) (m:ℤ):
    Continuous (fun s:X=>WienerActualForcingCorrection.disk η (V (a s)) (c s) m) := by
  let W:X→Plane→Plane:=fun s y=>V (a s) (c s+y)
  have hW:Continuous (Function.uncurry W):=
    hV.comp ((ha.comp continuous_fst).prodMk ((hc.comp continuous_fst).add continuous_snd))
  have hh:=RadialExteriorTimeContinuity.continuous_fourier_coefficient
    (S:=univ) hW.continuousOn (f:=0) (by simp) (by simp)
    (b:=0) (R:=4*η) (by simp) hη (by linarith : η≤4*η/4) m
  simpa only [W,WienerDiskForcingIdentity.areaNormal_zero,DiskExteriorForcing.normal,
    zero_add,WienerActualForcingCorrection.disk] using hh

theorem disk_eq_of_eq_on_ball {η:ℝ} (hη:0<η) {V W:Plane→Plane} {b:Plane}
    (he:∀x∈Metric.closedBall b (2*η),V x=W x):
    WienerActualForcingCorrection.disk η V b=WienerActualForcingCorrection.disk η W b := by
  have hx {y:Plane} (hy:‖y‖≤2):b+η • y∈Metric.closedBall b (2*η):=by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
    nlinarith only [hy,hη]
  have hi:(fun y:Plane=>DiskDensity.density 1 y • (η • V (b+η • y)))=
      (fun y:Plane=>DiskDensity.density 1 y • (η • W (b+η • y))):=by
    funext y
    by_cases hy:y∈Metric.ball (0:Plane) 1
    · have hn:‖y‖<1:=by simpa only [Metric.mem_ball,dist_zero_right] using hy
      rw [he _ (hx (hn.le.trans (by norm_num)))]
    · simp only [DiskDensity.density,indicator_of_notMem hy,zero_smul]
  funext m
  unfold WienerActualForcingCorrection.disk
  congr 1
  funext θ
  simp only [DiskExteriorForcing.normal,hi]
  rw [he _ (hx (by simp only [fourier_apply,Circle.norm_coe];norm_num))]

theorem continuousOn_forcing {η T:ℝ} (hη:0<η) {μ:ℝ→Plane→ℝ} {c:ℝ→Plane}
    (hc:ContinuousOn c (Icc 0 T))
    (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
    {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) {V:ℝ→Plane→Plane}
    (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x) (m:ℤ):
    ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T) := by
  let W:ℝ→Plane→Plane:=fun t x=>StreamTestDerivatives.streamTest Pe (t,x)
  have hW:Continuous (Function.uncurry W):=(StreamTestDerivatives.contDiff_streamTest hPe).continuous
  have hh:=continuous_disk_coefficients
    (X:=Icc (0:ℝ) T) ((continuous_const.mul continuous_subtype_val):Continuous (fun s:Icc (0:ℝ) T=>η^2*(s:ℝ)))
    (continuousOn_iff_continuous_domRestrict.mp hc) hW hη m
  rw [continuousOn_iff_continuous_domRestrict]
  apply hh.congr
  intro s
  have hs:=s.property
  have hF:=MaterialDiskForcingTime.forcing_eq_selected hη hMoment V hs
  change MaterialDiskForcingTime.forcing η V μ s=WienerActualForcingCorrection.disk η (V (η^2*s)) (c s) at hF
  exact (congrFun (disk_eq_of_eq_on_ball hη (he s hs)) m).trans (congrFun hF m).symm

theorem forcing_coefficient_ac {η T σ M:ℝ} (hT:0<T) (hM:0≤M)
    {μ:ℝ→Plane→ℝ} {V:ℝ→Plane→Plane}
    (hc:∀m:ℤ,ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T))
    (hJets:∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) ∧
      Summable (fun m=>weight σ 1 m*‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖) ∧
      wienerNorm σ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤M):
    ∀m:ℤ,LipschitzOnWith ⟨M/weight σ 1 m,div_nonneg hM (weight_pos σ 1 m).le⟩
      (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T) ∧
      AbsolutelyContinuousOnInterval (fun s=>MaterialDiskForcingTime.forcing η V μ s m) 0 T := by
  intro m
  have hbound (s:ℝ) (hs:s∈Ioo (0:ℝ) T):
      ‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖≤M/weight σ 1 m:=by
    have hh:=(hJets s hs).2.1.le_tsum m
      (fun j _=>mul_nonneg (weight_pos σ 1 j).le (norm_nonneg _))
    apply (le_div_iff₀ (weight_pos σ 1 m)).mpr
    rw [mul_comm]
    exact hh.trans (hJets s hs).2.2
  have hLip:=RadialOsgoodBoundaryTransport.lipschitz_of_interior_jets hT
    (div_nonneg hM (weight_pos σ 1 m).le) (hc m)
    (fun s hs=>((hJets s hs).1 m).hasDerivAt) hbound
  refine ⟨hLip,?_⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [uIcc_of_le hT.le] using hLip

theorem corrected_coefficient_ac {ρ η ε T M a b:ℝ} (hT:0<T) (hM:0≤M)
    {G:ℝ→WeightedWienerSpace.Space ℤ} (hG:ContDiffOn ℝ 1 G (Ioo 0 T))
    {μ:ℝ→Plane→ℝ} {V:ℝ→Plane→Plane}
    (hc:∀m:ℤ,ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T))
    (hJets:∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) ∧
      Summable (fun m=>weight ρ 1 m*‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖) ∧
      wienerNorm ρ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤M)
    (hsub:uIcc a b⊆Ioo (0:ℝ) T) (m:ℤ):
    AbsolutelyContinuousOnInterval (fun s=>CircularForcingCorrection.state ε
      (WeightedWienerSpace.coefficients (weight ρ 1) (G s)) (MaterialDiskForcingTime.forcing η V μ s) m) a b := by
  have hgc:ContDiffOn ℝ 1 (fun s=>WeightedWienerSpace.coefficients (weight ρ 1) (G s) m) (uIcc a b):=
    ((WeightedWienerSpace.coefficientCLM (weight ρ 1) m).restrictScalars ℝ).contDiff.comp_contDiffOn (hG.mono hsub)
  have hf:AbsolutelyContinuousOnInterval (fun s=>MaterialDiskForcingTime.forcing η V μ s m) a b:=
    (forcing_coefficient_ac hT hM hc hJets m).2.mono (fun s hs=>by
      simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self (hsub hs))
  have hi:AbsolutelyContinuousOnInterval
      (fun s=>inverse ε (MaterialDiskForcingTime.forcing η V μ s) m) a b:=by
    by_cases hm:2≤|(m:ℝ)|
    · simpa only [inverse,if_pos hm,div_eq_mul_inv,smul_eq_mul,mul_comm] using
        hf.const_smul ((frequency ε m)⁻¹)
    · simpa only [inverse,if_neg hm] using
        (contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>(0:ℂ))).contDiffOn.absolutelyContinuousOnInterval
  exact hgc.absolutelyContinuousOnInterval.add hi

end EulerLean.Patch.MaterialForcingAC
