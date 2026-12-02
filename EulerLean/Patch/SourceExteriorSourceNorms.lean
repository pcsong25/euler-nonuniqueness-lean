import EulerLean.Patch.SourceExteriorNormRegularity

/-!
# The literal all-tube exterior material coefficient

Source: PDF page 24 defines B as the maximum over frozen directions i of
the material-Jacobian norm on the UNION of ALL receiving balls j. Thus
the actual compact maximum has independent indices (i,j). The diagonal
coefficient in SourceExteriorNormRegularity remains a valid auxiliary
bound, and is proved below to be at most this literal all-pair maximum.

A and H retain their actual closed-union maxima from that module. The
closed-ball versions are continuous, measurable, integrable and dominate
every indicated derivative. Equality with the source open-ball essential
norms and the quantitative integrated budget remain separate statements.
-/

noncomputable section
namespace EulerLean.Patch.SourceExteriorSourceNorms

open Set Filter MeasureTheory Euler MaterialStreamHessian
open SourceExteriorNormRegularity
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The frozen transporting index and receiving-ball index are independent. -/
def materialNorm (r : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane)
    (V : ℝ → Plane → Plane) : ℝ → ℝ :=
  coefficient r (fun ij : ι × ι => b ij.2) (fun ij t x =>
    materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity ε b V t ij.1) (t, x))

theorem materialNorm_nonneg (r : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane)
    (V : ℝ → Plane → Plane) (t : ℝ) : 0 ≤ materialNorm r ε b V t :=
  coefficient_nonneg _ _ _ _

omit [DecidableEq ι] in
theorem coefficient_le {E : Type*} [NormedAddCommGroup E]
    {r t M : ℝ} {b : ι → ℝ → Plane} {F : ι → ℝ → Plane → E}
    (hM : 0 ≤ M)
    (hF : ∀ i z, z ∈ Metric.closedBall (0 : Plane) r → ‖F i t (b i t + z)‖ ≤ M) :
    coefficient r b F t ≤ M := by
  let M' : ℝ≥0 := ⟨M, hM⟩
  change ((Finset.univ.sup (fun i => sSup (Set.range (fun z : Metric.closedBall (0 : Plane) r =>
    ‖F i t (b i t + z)‖₊))) : ℝ≥0) : ℝ) ≤ (M' : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply csSup_le'
  rintro _ ⟨z, rfl⟩
  exact NNReal.coe_le_coe.mp (hF i z z.property)

/-- Actual smooth local V and AC separated center paths give continuity
of the all-pair material coefficient, including interval endpoints. -/
theorem continuousOn_materialNorm {r T ell : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    ContinuousOn (materialNorm r ε b V) (Icc (0 : ℝ) T) := by
  have hbc (j : ι) : Continuous (fun t : Icc (0 : ℝ) T => b j t) :=
    continuousOn_iff_continuous_domRestrict.mp (by simpa only [uIcc_of_le hT] using (hb j).continuousOn)
  have hp (j : ι) : Continuous (fun p : Icc (0 : ℝ) T × Metric.closedBall (0 : Plane) r =>
      ((p.1 : ℝ), b j p.1 + p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (((hbc j).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hmap (j : ι) (p : Icc (0 : ℝ) T × Metric.closedBall (0 : Plane) r) :
      ((p.1 : ℝ), b j p.1 + p.2) ∈ S := by
    apply hTube p.1 p.1.property j
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using p.2.property
  have hJ := contDiffOn_spatialJacobian hS hV
  have hDJ := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hJ
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, b i t) ∈ S :=
    hTube t ht i _ (Metric.mem_closedBall_self hr)
  have hpoint (i : ι) : Continuous (fun t : Icc (0 : ℝ) T =>
      PrescribedExteriorTransport.sourcePointVelocity ε b V t i) :=
    continuousOn_iff_continuous_domRestrict.mp
      (SourceMeanCenter.continuousOn_sourcePointVelocity ε hT hell hb hsep hS hV hgraph i)
  apply continuousOn_coefficient
  intro ij
  exact (hDJ.2.continuousOn.comp_continuous (hp ij.2) (hmap ij.2)).clm_apply
    (continuous_const.prodMk ((hpoint ij.1).comp continuous_fst))

/-- Every frozen direction is bounded on every receiving ball. No
diagonal restriction i=j is imposed. -/
theorem materialJacobian_le_materialNorm {r t : ℝ} (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S)
    (i j : ι) {x : Plane} (hx : x ∈ Metric.closedBall (b j t) r) :
    ‖materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)‖ ≤ materialNorm r ε b V t := by
  have hp (k : ι) : Continuous (fun z : Metric.closedBall (0 : Plane) r => (t, b k t + z)) := by fun_prop
  have hmap (k : ι) (z : Metric.closedBall (0 : Plane) r) : (t, b k t + z) ∈ S := by
    apply hTube k
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using z.property
  have hJ := contDiffOn_spatialJacobian hS hV
  have hDJ := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hJ
  have hF (ij : ι × ι) := (hDJ.2.continuousOn.comp_continuous (hp ij.2) (hmap ij.2)).clm_apply
    (continuous_const : Continuous (fun _ : Metric.closedBall (0 : Plane) r =>
      ((1 : ℝ), PrescribedExteriorTransport.sourcePointVelocity ε b V t ij.1)))
  have hz : x - b j t ∈ Metric.closedBall (0 : Plane) r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hx
  have heq : b j t + (x - b j t) = x := by abel
  have hbound := norm_le_coefficient (b := fun ij : ι × ι => b ij.2) (t := t)
    (F := fun ij s z => materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity ε b V s ij.1) (s, z)) hF (i, j) hz
  simpa only [heq, materialNorm] using hbound

theorem diagonal_materialNorm_le {r t : ℝ} (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    SourceExteriorNormRegularity.materialNorm r ε b V t ≤ materialNorm r ε b V t := by
  apply coefficient_le (materialNorm_nonneg r ε b V t)
  intro i z hz
  apply materialJacobian_le_materialNorm ε hS hV hTube i i
  simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz

theorem source_norms_continuous {r T ell : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    ContinuousOn (spatialNorm r b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (materialNorm r ε b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (hessianNorm r b V) (Icc (0 : ℝ) T) := by
  have hAH := SourceExteriorNormRegularity.source_norms_continuous hr hT hell ε hb hsep hS hV hTube
  exact ⟨hAH.1, continuousOn_materialNorm hr hT hell ε hb hsep hS hV hTube, hAH.2.2⟩

theorem source_norms_measurable_and_integrable {r T ell : ℝ}
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    (AEStronglyMeasurable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (AEStronglyMeasurable (materialNorm r ε b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (materialNorm r ε b V) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (AEStronglyMeasurable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T))) := by
  have hAH := SourceExteriorNormRegularity.source_norms_measurable_and_integrable hr hT hell ε hb hsep hS hV hTube
  have hB : Integrable (materialNorm r ε b V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (continuousOn_materialNorm hr hT hell ε hb hsep hS hV hTube).integrableOn_compact isCompact_Icc
  exact ⟨hAH.1, ⟨hB.aestronglyMeasurable, hB⟩, hAH.2.2⟩

end EulerLean.Patch.SourceExteriorSourceNorms
