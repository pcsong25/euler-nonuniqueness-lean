import EulerLean.Patch.Lemma42
import EulerLean.Vortex.SourceArcSetGeometry
import EulerLean.Vortex.SourcePairStageGeometry
import EulerLean.Patch.BootstrapRegimeGeometry

/-! The geometric inputs to Lemma 4.2 from the three stages of Definition 4.1.
The outgoing radius uses the two pair lengths at the supplied physical entry time.
The chart and arc share the same allowance chosen from one isolated reference. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Lemma42StageGeometry
open Set MeasureTheory Euler TransportMoment Vortex Vortex.ConfigurationField Vortex.GeneralPairs
open scoped ENNReal

open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry CorrectedEnergyStatic
open HierarchySourceCurrentWeightedDefectC1

def entryLength (b : Configuration) : ℝ := min ‖d₁ b‖ ‖d₂ b‖

private theorem pair_bounds {entry now : Configuration} {d : ℝ} (hd : 0<d) {e : Plane} (he : ‖e‖=1)
    (ha : 15*d/16 ≤ ‖d₁ entry‖ ∧ ‖d₁ entry‖ ≤ 3*d/2)
    (hb : 15*d/16 ≤ ‖d₂ entry‖ ∧ ‖d₂ entry‖ ≤ 3*d/2)
    (h₃ : ‖d₁ now-d₁ entry‖ ≤ 3*d/16) (h₄ : ‖d₂ now-d₂ entry‖ ≤ 3*d/16)
    (hcone : 4*d ≤ inner ℝ (GeneralPairs.q now) e) :
    ∀ i j : Fin 4, i≠j → (3/4:ℝ)*d ≤ ‖now i-now j‖ := by
  have hNow (u v : Plane) (hv : 15*d/16≤‖v‖ ∧ ‖v‖≤3*d/2) (hm : ‖u-v‖ ≤ 3*d/16) :
      (3/4:ℝ)*d≤‖u‖ ∧ ‖u‖≤2*d := by
    have h₁ := norm_sub_norm_le u v
    have h₂ := norm_sub_norm_le v u
    rw [norm_sub_rev] at h₂
    constructor <;> linarith only [hv.1,hv.2,hm,h₁,h₂,hd]
  have hA := hNow (d₁ now) _ ha h₃
  have hB := hNow (d₂ now) _ hb h₄
  have hQ : 4*d ≤ ‖GeneralPairs.q now‖ := by simpa only [he,mul_one] using hcone.trans (real_inner_le_norm _ _)
  have hMinus : ‖(d₁ now-d₂ now)/2‖≤2*d := by
    rw [norm_div]; norm_num; linarith only [norm_sub_le (d₁ now) (d₂ now),hA.2,hB.2]
  have hPlus : ‖(d₁ now+d₂ now)/2‖≤2*d := by
    rw [norm_div]; norm_num; linarith only [norm_add_le (d₁ now) (d₂ now),hA.2,hB.2]
  have hCross (v : Plane) (hv : ‖v‖≤2*d) : (3/4:ℝ)*d≤‖GeneralPairs.q now+v‖ ∧ (3/4:ℝ)*d≤‖GeneralPairs.q now-v‖ := by
    have h₁ := norm_sub_le (GeneralPairs.q now+v) v
    have h₂ := norm_add_le (GeneralPairs.q now-v) v
    rw [add_sub_cancel_right] at h₁
    rw [sub_add_cancel] at h₂
    constructor <;> linarith only [hQ,hv,h₁,h₂,hd]
  have h01 : (3/4:ℝ)*d≤‖now 0-now 1‖ := by
    convert! (hCross _ hMinus).1 using 2
    unfold GeneralPairs.q m₁ m₂ d₁ d₂
    ring
  have h03 : (3/4:ℝ)*d≤‖now 0-now 3‖ := by
    convert! (hCross _ hPlus).1 using 2
    unfold GeneralPairs.q m₁ m₂ d₁ d₂
    ring
  have h21 : (3/4:ℝ)*d≤‖now 2-now 1‖ := by
    convert! (hCross _ hPlus).2 using 2
    unfold GeneralPairs.q m₁ m₂ d₁ d₂
    ring
  have h23 : (3/4:ℝ)*d≤‖now 2-now 3‖ := by
    convert! (hCross _ hMinus).2 using 2
    unfold GeneralPairs.q m₁ m₂ d₁ d₂
    ring
  have h02 : (3/4:ℝ)*d≤‖now 0-now 2‖ := hA.1
  have h13 : (3/4:ℝ)*d≤‖now 1-now 3‖ := hB.1
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | assumption | rw [norm_sub_rev]; assumption

private theorem scaled_gap {d c : ℝ} (hd : 0 < d) {b y : Configuration} {z : Plane}
    (he : ∀ j, b j=z+d • y j) (hg : ∀ i j : Fin 4, i≠j → c≤‖y i-y j‖) :
    ∀ i j : Fin 4, i≠j → c*d ≤ ‖b i-b j‖ := by
  intro i j hij
  rw [he,he,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd,mul_comm c d]
  exact mul_le_mul_of_nonneg_left (hg i j hij) hd.le

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

/-- Fixed chart, arc and cone constants relative to the same isolated orbit. -/
structure Static (C : Constants) (ref : ℝ → VortexState) : Prop where
  chart : ∀ p : FullChartSmooth.Parameters, |p.1.2.1| ≤ 2*C.hStar → |p.1.2.2| ≤ C.δstar →
    |p.1.1-1| ≤ C.δstar → ‖p.2.2‖ ≤ C.δstar →
    ∀ i j : Fin 4, i ≠ j → C.cstar ≤ ‖FullChartSmooth.inverseConfiguration p i-FullChartSmooth.inverseConfiguration p j‖
  compactGap : C.cstar ≤ 3/4
  cone : 4 ≤ C.c₀*C.Kout
  arc : ∀ y : Configuration,
    Metric.infDist y (SourceArcSetGeometry.arcSet C.Tplus (fun s => centralState (ref s).1 (ref s).2)) ≤ 2*C.δarc →
      ∀ i j : Fin 4, i ≠ j → 2*C.cstar ≤ ‖y i-y j‖

/-- The two physical pair lengths at the actual outgoing time. -/
def Entry (C : Constants) (h : Pair q L N hq) (H : ℝ) : Prop :=
  C.ε₀ ≤ 3/16 ∧ ∀ n ≤ N, ∀ s, outgoing q L N n H C.hStar C.Rout (tags h) = some s →
    let b := BootstrapFinitePair.centers h 1 n s
    let d := Scales.d q L n
    (15*d/16 ≤ ‖d₁ b‖ ∧ ‖d₁ b‖ ≤ 3*d/2) ∧ (15*d/16 ≤ ‖d₂ b‖ ∧ ‖d₂ b‖ ≤ 3*d/2)

/-- At a common endpoint the larger pair neighborhood suffices for both stages. -/
def allowance (C : Constants) (h : Pair q L N hq) (H : ℝ) (mode : Fin 2) (t : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if inStage q L N n H C.hStar C.Rout (tags h) mode .pair t then 3/4 else C.cstar

private theorem vanishes {f : Plane → ℝ} (h1 : MemLp f 1 volume) (hpos : ∀ᵐ y ∂volume, 0 ≤ f y)
    {b : Plane} {r R : ℝ} (hs : SourceEssentialSupport.essentialSupport f ⊆ Metric.ball b r) (hr : r ≤ R) :
    ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall b R → f y=0 := by
  filter_upwards [SourceEssentialSupport.ae_zero_outside h1.aestronglyMeasurable hpos] with y hy hout
  exact hy (fun hin => hout (Metric.closedBall_subset_closedBall hr (Metric.ball_subset_closedBall (hs hin))))

private theorem chart_gap {C : Constants} {h : Pair q L N hq} {mode : Fin 2} {n : ℕ} {t : ℝ}
    {ref : ℝ → VortexState} (hstatic : Static C ref)
    (hchart : InChart C h mode n t)
    (hTop : ∀ i, MemLp (tags h mode n i t) ⊤ volume) {z : Plane} {r : ℝ}
    (hs : ∀ i, ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall z r → tags h mode n i t y=0) :
    ∀ i j : Fin 4, i≠j → C.cstar*Scales.d q L n ≤ ‖BootstrapFinitePair.centers h mode n t i-BootstrapFinitePair.centers h mode n t j‖ := by
  let d := Scales.d q L n
  let y := fun i => center (CanonicalSpatialRescaling.density d 1 (tags h mode n i t))
  have hd : 0 < d := Scales.d_pos q L n
  obtain ⟨⟨p,hp,he⟩,_,_,hU,hV,hA,hξ⟩ := hchart
  have hcoord := LocalChart.fromSaddle_coordinates_of_domain p.1.1 p.1.2.1 p.1.2.2 p.2.1 hp.1.1 hp.1.2
  rw [he] at hU hV hA hξ
  obtain ⟨ha,hu,hv⟩ := hcoord
  let z := (Reconstruction.fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1).1
  let w := (Reconstruction.fromSaddle p.1.1 p.1.2.1 p.1.2.2 p.2.1).2
  have hAz : 0 < Intrinsic.A z w := ha.symm ▸ hp.1.1
  have hRz : 0 < Intrinsic.R z w := by
    change 0 < Intrinsic.R (Reconstruction.positive _ _ _ _) (Reconstruction.negative _ _ _ _)
    rw [Reconstruction.intrinsic_R _ _ _ _ hp.1.1 (inverseRadius_pos _ _ hp.1.1)]
    exact inverseRadius_pos _ _ hp.1.1
  have hu' := (ForwardChart.actualU_eq_intrinsicU z w hAz hRz).trans hu
  have hv' := (ForwardChart.actualV_eq_intrinsicV z w hAz hRz).trans hv
  change |ActualSaddle.U z w| ≤ _ at hU
  change |ActualSaddle.V z w| ≤ _ at hV
  change |Intrinsic.A z w-1| ≤ _ at hA
  rw [hu'] at hU
  rw [hv'] at hV
  rw [show Intrinsic.A z w=p.1.1 from ha] at hA
  have hG := hstatic.chart p hU hV hA hξ
  have hrec := OffsetErrors.configuration_reconstruction y
  change CenteredChart.axesCLM y = FullChartSmooth.inverseTuple p at he
  rw [he] at hrec
  let z₀ := Vortex.centroid (y 0) (y 1) (y 2) (y 3)
  have hcent (i : Fin 4) : BootstrapFinitePair.centers h mode n t i = d • y i := by
    have hi := (SourceProbabilityMoments.centroid hd (hTop i) (hs i)).2.2
    change _ = d • center (CanonicalSpatialRescaling.density d 1 (tags h mode n i t))
    rw [hi,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rfl
  apply scaled_gap hd (z:=d • z₀) (y:=FullChartSmooth.inverseConfiguration p)
  · intro i
    have hi := congrFun hrec i
    change z₀ + FullChartSmooth.inverseConfiguration p i = y i at hi
    rw [hcent,←hi,smul_add]
  · exact hG

/-- Eight times the actual pair support radius lies in the quarter neighborhood
for the dipole estimate. Four times the radius lies in the eighth neighborhood. -/
theorem receiving_radii {C : Constants} {h : Pair q L N hq} {H s : ℝ} (hm : Entry C h H) {n : ℕ} (hn : n≤N)
    (hout : outgoing q L N n H C.hStar C.Rout (tags h) = some s) :
    32*pairRadius h n s ≤ 3/4 ∧
    4*(pairRadius h n s * Scales.d q L n) ≤ (3/4:ℝ)*Scales.d q L n/8 ∧
    8*(pairRadius h n s * Scales.d q L n) ≤ (3/4:ℝ)*Scales.d q L n/4 := by
  let d := Scales.d q L n
  let ell := entryLength (BootstrapFinitePair.centers h 1 n s)
  have hd : 0<d := Scales.d_pos q L n
  have hel : ell ≤ 3*d/2 := (min_le_left _ _).trans (hm.2 n hn s hout).1.2
  have he : pairRadius h n s*d=ell/64 := by change ell/(64*d)*d=ell/64; field_simp
  have h₁ : 32*pairRadius h n s ≤ 3/4 := by
    change 32*(ell/(64*d)) ≤ 3/4
    field_simp
    linarith only [hel]
  exact ⟨h₁,by change 4*(pairRadius h n s*d) ≤ (3/4:ℝ)*d/8; rw [he]; linarith only [hel],
    by change 8*(pairRadius h n s*d) ≤ (3/4:ℝ)*d/4; rw [he]; linarith only [hel]⟩

/-- The native geometric clauses of Definition 4.1 give precisely the instantaneous
hypotheses for the five estimates, including overlapping stages and both endpoints. -/
theorem of_regime {C : Constants} {h : Pair q L N hq} {H : ℝ} {ref : ℝ → VortexState} {direction : ℕ → Circle}
    (hs : Static C ref) (hm : Entry C h H) (hg : Geometry C h H ref direction)
    (mode : Fin 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    ClosedNonselfExteriorEstimates.GeometryAt q L C.δloc C.cstar N (tags h mode) (allowance C h H mode t) t (reference h mode t) := by
  classical
  have hunit : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hg.1.2⟩
  have hNow (n : ℕ) (i : Fin 4) : MemLp (tags h mode n i t) 1 volume ∧ MemLp (tags h mode n i t) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ tags h mode n i t y) := by
    have hmp := ((h.evolution mode).regularLagrangianFlow.inverse_at t hunit).inverse_measurePreserving
    exact ⟨(TranslatedDiskLp.memLp _ _ 1).comp_measurePreserving hmp, (TranslatedDiskLp.memLp _ _ ⊤).comp_measurePreserving hmp,
      Filter.Eventually.of_forall (fun x => DiskDensity.density_nonneg _ _)⟩
  have hc : 0<C.cstar := hg.2.1.2.2.2.2.1
  have hco (n : ℕ) (hn : n ≤ N) (i : Fin 4) := vanishes (hNow n i).1 (hNow n i).2.2 ((hg.2.2 mode n hn t ht).2.1 i) le_rfl
  have hlocal (n : ℕ) (hn : n≤N) :
      let σ := allowance C h H mode t n
      let d := Scales.d q L n
      C.cstar ≤ σ ∧ σ ≤ 1 ∧
      (∀ i j : Fin 4, i≠j → σ*d ≤ ‖BootstrapFinitePair.centers h mode n t i-BootstrapFinitePair.centers h mode n t j‖) ∧
      ∀ i : Fin 4, ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (BootstrapFinitePair.centers h mode n t i) (σ*d/32) →
        tags h mode n i t y=0 := by
    let d := Scales.d q L n
    have hd : 0<d := Scales.d_pos q L n
    have hgₙ := hg.2.2 mode n hn t ht
    dsimp only
    by_cases hp : inStage q L N n H C.hStar C.Rout (tags h) mode .pair t
    · simp only [allowance,if_pos hp]
      rcases hp with ⟨rfl,s,hst,hout⟩
      have hh := hgₙ.2.2.2.2.2.2 ⟨rfl,s,hst,hout⟩ s hout
      obtain ⟨he₁,he₂⟩ := hm.2 n hn s hout
      have heℓ : C.ε₀*d ≤ 3*d/16 := (mul_le_mul_of_nonneg_right hm.1 hd.le).trans_eq (by ring)
      have hcone := SourcePairStageGeometry.cone_lower hd.le (le_of_lt (show 0<C.c₀ from hg.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) hs.cone
        (div_nonneg (Scales.Gamma_pos q L n).le hd.le) (sub_nonneg.mpr hst) hh.1.1
      have hbounds := pair_bounds hd (Circle.norm_coe _) he₁ he₂ (hh.1.2.2.2.1.trans heℓ) (hh.1.2.2.2.2.1.trans heℓ) hcone
      have hrad := mul_le_mul_of_nonneg_right (receiving_radii hm hn hout).1 hd.le
      have hr : pairRadius h n s*d ≤ (3/4:ℝ)*d/32 := by linarith only [hrad]
      exact ⟨(hs.compactGap.trans (by norm_num)),by norm_num,hbounds,
        fun i => vanishes (hNow n i).1 (hNow n i).2.2 (hh.2 i) hr⟩
    · simp only [allowance,if_neg hp]
      obtain ⟨st,hst⟩ := covers (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h) mode ht.1
      have hcomp : inStage q L N n H C.hStar C.Rout (tags h) mode .chart t ∨
          inStage q L N n H C.hStar C.Rout (tags h) mode .arc t := by
        cases st with
        | chart => exact Or.inl hst
        | arc => exact Or.inr hst
        | pair => exact (hp hst).elim
      refine ⟨le_rfl,hs.compactGap.trans (by norm_num),?_,fun i => vanishes (hNow n i).1 (hNow n i).2.2
        (hgₙ.2.2.2.1 hcomp i) (by ring_nf; exact le_rfl)⟩
      rcases hcomp with hchart | harc
      · exact chart_gap hs (hgₙ.2.2.2.2.1 hchart).1
          (fun i => (hNow n i).2.1) (hco n hn)
      · obtain ⟨rfl,hnN,⟨te,hte,hpos⟩,hout⟩ := harc
        have hh := hgₙ.2.2.2.2.2.1 ⟨rfl,hnN,⟨te,hte,hpos⟩,hout⟩ te hpos
        let b := BootstrapFinitePair.centers h 1 n t
        let z := Vortex.centroid (b 0) (b 1) (b 2) (b 3)
        apply scaled_gap hd (y:=centered h 1 n t) (z:=z)
        · intro i
          change b i = z+d • (d⁻¹ • (b i-z))
          rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,add_sub_cancel]
        · exact fun i j hij => (show C.cstar ≤ 2*C.cstar from by linarith only [hc]).trans (hs.arc _ hh.1 i j hij)
  exact ⟨fun n hn => (hlocal n hn).1,fun n hn => (hlocal n hn).2.1,hco,
    fun n hn i j hj => (hlocal n hn).2.2.1 i j (Finset.mem_erase.mp hj).1.symm,fun n hn => (hlocal n hn).2.2.2⟩

end EulerLean.Patch.Lemma42StageGeometry
