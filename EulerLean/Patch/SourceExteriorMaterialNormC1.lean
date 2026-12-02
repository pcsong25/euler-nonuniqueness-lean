import EulerLean.Patch.SourceExteriorNormIdentification
import EulerLean.Patch.SourceMeanCenterC0

/-!
# Literal all-receiver material norms from interior C1 data

Source PDF p.24: the frozen index i and receiving-ball index j are
independent. The unchanged literal B is the finite maximum of the raw
L-infinity norms on the ENTIRE union of receiving open balls. Actual
C1 of the original spatial Jacobian gives continuity of its actual
material derivative only on the supplied OPEN interior tube. Closed
center paths, separation and actual V continuity derive the true point
velocity paths before forming the compact all-pair maximum.

The open-essential/closed-compact identity establishes raw finiteness
before toReal. The literal B is C0 ONLY on Ioo(0,T). Null endpoints then
transfer its actual AE measurability to Icc(0,T), and a genuine L1
material envelope proves L1 of that SAME B. Neither endpoint material
finiteness/C0, joint time infinity, a numerical source budget, a PDE
law nor a stopped-family construction is asserted or assumed.
The radius below is the receiving radius (2*r in the manuscript).
-/

noncomputable section
namespace EulerLean.Patch.SourceExteriorMaterialNormC1
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem offset_continuity {r T : ℝ} (ε : ι → ℝ)
    {b : ι → ℝ → Plane} {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)}
    (hb : ∀ j, ContinuousOn (b j) (Ioo (0 : ℝ) T))
    (hp : ∀ i, ContinuousOn (fun t => PrescribedExteriorTransport.sourcePointVelocity ε b V t i)
      (Ioo (0 : ℝ) T))
    (hS : IsOpen S) (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) S)
    (hTube : ∀ t ∈ Ioo (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t,x) ∈ S) :
    ∀ i j, Continuous (fun p : Ioo (0 : ℝ) T × Metric.closedBall (0 : Plane) r =>
      materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V p.1 i) (p.1,b j p.1+p.2)) := by
  have hD := hG.continuousOn_fderiv_of_isOpen hS le_rfl
  have hbc (j : ι) : Continuous (fun t : Ioo (0 : ℝ) T => b j t) :=
    continuousOn_iff_continuous_domRestrict.mp (hb j)
  have hpc (i : ι) : Continuous (fun t : Ioo (0 : ℝ) T =>
      PrescribedExteriorTransport.sourcePointVelocity ε b V t i) :=
    continuousOn_iff_continuous_domRestrict.mp (hp i)
  intro i j
  have hMap : Continuous (fun p : Ioo (0 : ℝ) T × Metric.closedBall (0 : Plane) r =>
      ((p.1 : ℝ),b j p.1+p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (((hbc j).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hInside (p : Ioo (0 : ℝ) T × Metric.closedBall (0 : Plane) r) :
      ((p.1 : ℝ),b j p.1+p.2) ∈ S := by
    apply hTube p.1 p.1.property j
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using p.2.property
  exact (hD.comp_continuous hMap hInside).clm_apply
    (continuous_const.prodMk ((hpc i).comp continuous_fst))

/-- Interior C0, closed-time AE measurability, genuine raw norm identity
and finiteness, actual L-infinity membership and ALL i/j point bounds. -/
theorem properties {r T ell : ℝ} (hr : 0 < r) (hell : 0 < ell) (ε : ι → ℝ)
    {b : ι → ℝ → Plane} (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t-b j t‖)
    {V : ℝ → Plane → Plane} {C S : Set (ℝ × Plane)}
    (hV : ContinuousOn (Function.uncurry V) C)
    (hGraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t,b i t) ∈ C)
    (hS : IsOpen S) (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) S)
    (hTube : ∀ t ∈ Ioo (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t,x) ∈ S) :
    ContinuousOn (SourceExteriorNormIdentification.materialNorm r ε b V) (Ioo (0 : ℝ) T) ∧
      AEStronglyMeasurable (SourceExteriorNormIdentification.materialNorm r ε b V)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      ∀ t ∈ Ioo (0 : ℝ) T,
        (Finset.univ.sup (fun i => eLpNorm (fun x => materialJacobian (Function.uncurry V)
          (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)))) < ⊤ ∧
        (Finset.univ.sup (fun i => eLpNorm (fun x => materialJacobian (Function.uncurry V)
          (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)))) =
          ENNReal.ofReal (SourceExteriorSourceNorms.materialNorm r ε b V t) ∧
        SourceExteriorNormIdentification.materialNorm r ε b V t =
          SourceExteriorSourceNorms.materialNorm r ε b V t ∧
        (∀ i, MemLp (fun x => materialJacobian (Function.uncurry V)
          (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t))) ∧
        ∀ i j x, x ∈ Metric.closedBall (b j t) r →
          ‖materialJacobian (Function.uncurry V)
            (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)‖ ≤
              SourceExteriorNormIdentification.materialNorm r ε b V t := by
  have hD := hG.continuousOn_fderiv_of_isOpen hS le_rfl
  have hFields (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (i j : ι) :
      ContinuousOn (fun x => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x))
        (Metric.closedBall (b j t) r) :=
    (hD.comp (continuousOn_const.prodMk continuousOn_id) (hTube t ht j)).clm_apply continuousOn_const
  have hEq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      (Finset.univ.sup (fun i => eLpNorm (fun x => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)))) =
      ENNReal.ofReal (SourceExteriorSourceNorms.materialNorm r ε b V t) := by
    have hh := CompactBallEssentialNorm.max_eLpNorm_top_iUnion_balls_eq (b := fun j => b j t)
      (F := fun i x => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)) hr (hFields t ht)
    simp_rw [CompactBallEssentialNorm.closedBallNorm_eq_offset] at hh
    simpa only [SourceExteriorNormIdentification.neighborhood,SourceExteriorSourceNorms.materialNorm,
      SourceExteriorNormRegularity.coefficient,ENNReal.ofReal_coe_nnreal] using hh
  have hNormEq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      SourceExteriorNormIdentification.materialNorm r ε b V t =
        SourceExteriorSourceNorms.materialNorm r ε b V t :=
    (congrArg ENNReal.toReal (hEq t ht)).trans
      (ENNReal.toReal_ofReal (SourceExteriorSourceNorms.materialNorm_nonneg r ε b V t))
  have hp (i : ι) := SourceMeanCenterC0.continuousOn_sourcePointVelocity ε hell hb hsep
    (S := fun _ => C) (fun _ => hV) hGraph i
  have hOffset := offset_continuity ε (fun i => (hb i).mono Ioo_subset_Icc_self)
    (fun i => (hp i).mono Ioo_subset_Icc_self) hS hG hTube
  have hClosed : ContinuousOn (SourceExteriorSourceNorms.materialNorm r ε b V) (Ioo (0 : ℝ) T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun t : Ioo (0 : ℝ) T =>
        (Finset.univ.sup (fun ij : ι × ι => sSup (Set.range (fun z : Metric.closedBall (0 : Plane) r =>
          ‖materialJacobian (Function.uncurry V)
            (PrescribedExteriorTransport.sourcePointVelocity ε b V t ij.1) (t,b ij.2 t+z)‖₊))) : ℝ≥0)) := by
      apply Continuous.finset_sup_apply
      intro ij _
      simpa only [image_univ] using
        (isCompact_univ : IsCompact (univ : Set (Metric.closedBall (0 : Plane) r))).continuous_sSup
          (hOffset ij.1 ij.2).nnnorm
    exact NNReal.continuous_coe.comp hc
  have hLiteral := hClosed.congr (fun t ht => hNormEq t ht)
  have hASM : AEStronglyMeasurable (SourceExteriorNormIdentification.materialNorm r ε b V)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    have hh := hLiteral.aestronglyMeasurable (μ := (volume : Measure ℝ)) measurableSet_Ioo
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  refine ⟨hLiteral,hASM,?_⟩
  intro t ht
  refine ⟨by rw [hEq t ht]; exact ENNReal.ofReal_lt_top,hEq t ht,hNormEq t ht,?_,?_⟩
  · intro i
    have hF : ContinuousOn (fun x => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x))
        (SourceExteriorNormIdentification.neighborhood r b t) :=
      ContinuousOn.iUnion_of_isOpen
        (fun j => (hFields t ht i j).mono Metric.ball_subset_closedBall) (fun _ => Metric.isOpen_ball)
    refine ⟨hF.aestronglyMeasurable (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet,?_⟩
    exact (Finset.le_sup (f := fun i => eLpNorm (fun x => materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)) ⊤
      ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)))
      (Finset.mem_univ i)).trans_lt (by rw [hEq t ht]; exact ENNReal.ofReal_lt_top)
  · intro i j x hx
    rw [hNormEq t ht]
    have hz : x-b j t ∈ Metric.closedBall (0 : Plane) r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hx
    have hCo (ij : ι × ι) : Continuous (fun z : Metric.closedBall (0 : Plane) r =>
        materialJacobian (Function.uncurry V)
          (PrescribedExteriorTransport.sourcePointVelocity ε b V t ij.1) (t,b ij.2 t+z)) :=
      (hOffset ij.1 ij.2).comp
        ((continuous_const : Continuous (fun _ : Metric.closedBall (0 : Plane) r =>
          (⟨t,ht⟩ : Ioo (0 : ℝ) T))).prodMk continuous_id)
    have hh := SourceExteriorNormRegularity.norm_le_coefficient
      (b := fun ij : ι × ι => b ij.2)
      (F := fun ij s z => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V s ij.1) (s,z)) hCo (i,j) hz
    simpa only [SourceExteriorSourceNorms.materialNorm,add_sub_cancel] using hh

/-- A genuine integrable envelope for the actual material rows gives
L1 of the original literal B. No B-measurability/L1 or time-jet input is
used; arbitrary endpoint values are harmless by Lebesgue nullity. -/
theorem integrable {r T ell : ℝ} (hr : 0 < r) (hell : 0 < ell) (ε : ι → ℝ)
    {b : ι → ℝ → Plane} (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t-b j t‖)
    {V : ℝ → Plane → Plane} {C S : Set (ℝ × Plane)}
    (hV : ContinuousOn (Function.uncurry V) C)
    (hGraph : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t,b i t) ∈ C)
    (hS : IsOpen S) (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) S)
    (hTube : ∀ t ∈ Ioo (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t,x) ∈ S)
    {E : ℝ → ℝ} (hE : Integrable E ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hBound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i j x,
      x ∈ Metric.closedBall (b j t) r →
        ‖materialJacobian (Function.uncurry V)
          (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t,x)‖ ≤ E t) :
    Integrable (SourceExteriorNormIdentification.materialNorm r ε b V)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have h := properties hr hell ε hb hsep hV hGraph hS hG hTube
  have hDom : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      ‖SourceExteriorNormIdentification.materialNorm r ε b V t‖ ≤ ‖E t‖ := by
    filter_upwards [hBound,ae_restrict_mem measurableSet_Ioo] with t ht htm
    rw [Real.norm_eq_abs,abs_of_nonneg (SourceExteriorNormIdentification.norms_nonneg r ε b V t).2.1,
      (h.2.2 t htm).2.2.1]
    apply SourceExteriorSourceNorms.coefficient_le (norm_nonneg (E t))
    intro ij z hz
    have hx : b ij.2 t+z ∈ Metric.closedBall (b ij.2 t) r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    exact (ht ij.1 ij.2 _ hx).trans (le_abs_self (E t))
  have hDomClosed : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      ‖SourceExteriorNormIdentification.materialNorm r ε b V t‖ ≤ ‖E t‖ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hDom
  exact hE.mono h.2.1 hDomClosed

end EulerLean.Patch.SourceExteriorMaterialNormC1
