import EulerLean.Patch.MaterialReceiverSectionPhase
import EulerLean.Patch.StoppedReceiverEffectiveRate
import EulerLean.Patch.ReferenceChartUpperGradientProjection

/-! The signed rigid-frame part of (5.22) at the original section
angle, on the effective receiver clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialReceiverSignedProjection
open Set Filter MeasureTheory Scales Vortex SignedMoment ReceiverCoefficient SignedCoefficient ReceiverShootingPhaseInterval
open CurrentWeightedDifferenceIntegral SelectedCurrentAdjacentLineHelper SourceSaddleRateDifference
open ReferenceChartUpperGradientProjection WeightedPhysicalGradientTails
open scoped Topology

/-- The actual difference of the two physical upper-gradient projections
at their respective material means, in units of εₖ. -/
def signal (q L te : ℝ) (N k : ℕ) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (φQ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (contribution q L te N k μ (φQ te) s-contribution q L te N k μQ (φQ te) s)/epsilon q L k

private theorem primitive_difference {b f g : ℝ → ℝ} {S price : ℝ} (hS : 0 ≤ S)
    (hf : IntervalIntegrable (fun s => weight b s*f s) volume 0 S)
    (hg : IntervalIntegrable (fun s => weight b s*g s) volume 0 S)
    (hErr : (∫ s in 0..S, weight b s*|f s-g s|) ≤ price) :
    |(∫ s in 0..S, weight b s*f s)-(∫ s in 0..S, weight b s*g s)| ≤ price := by
  rw [←intervalIntegral.integral_sub hf hg]
  have hBd := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun s => weight b s*(f s-g s)) hS
  have hw (s : ℝ) : |weight b s|=weight b s := abs_of_nonneg (Real.exp_pos _).le
  simp only [abs_mul,hw] at hBd
  simpa only [←mul_sub] using hBd.trans hErr

/-- At every covered endpoint, both changes in the forcing are measured
in weighted absolute integral. This transfers the signed model value to
the true pair of projected material gradients. -/
theorem transfer {q L te S K a₀ C₀ P Q V : ℝ} {N k : ℕ} {u : ℝ → VortexState}
    (ha : a₀ < 0) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hL : 0 < L) (hS : 0 ≤ S) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (θ : ℝ) (φQ b : ℝ → ℝ)
    (hw : ContinuousOn (weight b) (Icc (0:ℝ) S))
    (hT : ContinuousOn (contribution q L te N k μ (φQ te)) (Icc (0:ℝ) S))
    (hQ : ContinuousOn (contribution q L te N k μQ (φQ te)) (Icc (0:ℝ) S))
    (hProjection : Weighted b (error q L te N k μ μQ u θ (φQ te)) S P)
    (hPhase : Weighted b (fun s => |actualForcing u (timeRatio q L k) (θ+φQ te+Real.pi/4) s-
      actualForcing u (timeRatio q L k) (MaterialReceiverSectionPhase.relative μ k te θ φQ) s|) S Q)
    (hModel : |(∫ s in 0..S, weight b s*actualForcing u (timeRatio q L k)
      (MaterialReceiverSectionPhase.relative μ k te θ φQ) s)-H (MaterialReceiverSectionPhase.relative μ k te θ φQ)| ≤ V) :
    let f := signal q L te N k μ μQ φQ
    ContinuousOn f (Icc (0:ℝ) S) ∧ IntervalIntegrable (fun s => weight b s*f s) volume 0 S ∧
    |(∫ s in 0..S, weight b s*f s)-H (MaterialReceiverSectionPhase.relative μ k te θ φQ)| ≤ P+Q+V := by
  let r := timeRatio q L k
  let eps := epsilon q L k
  let ψ := MaterialReceiverSectionPhase.relative μ k te θ φQ
  let φ := θ+φQ te+Real.pi/4
  let f := signal q L te N k μ μQ φQ
  let F := fun x : ℝ → ℝ => ∫ s in 0..S, weight b s*x s
  have hε : 0 < eps := epsilon_pos hL q k
  have hf : ContinuousOn f (Icc (0:ℝ) S) := (hT.sub hQ).div_const _
  have hfi : IntervalIntegrable (fun s => weight b s*f s) volume 0 S := (hw.mul hf).intervalIntegrable_of_Icc hS
  have hki (x : ℝ) : IntervalIntegrable (fun s => weight b s*actualForcing u r x s) volume 0 S :=
    (hw.mul ((continuousOn_actualForcing ha (timeRatio_pos q L k) (fun t ht => (hSource.1 t ht).2) x).mono
      Icc_subset_Ici_self)).intervalIntegrable_of_Icc hS
  have hEq (s : ℝ) : |f s-actualForcing u r φ s| = error q L te N k μ μQ u θ (φQ te) s := by
    dsimp only [f,signal,error,φ,r]
    rw [div_sub' hε.ne',abs_div,abs_of_pos hε]
  have hP : |F f-F (actualForcing u r φ)| ≤ P := primitive_difference hS hfi (hki φ) (by
    simp_rw [hEq]; exact hProjection.2.2.2)
  have hQ' : |F (actualForcing u r φ)-F (actualForcing u r ψ)| ≤ Q :=
    primitive_difference hS (hki φ) (hki ψ) hPhase.2.2.2
  have hTri := (abs_sub_le (F f) (F (actualForcing u r φ)) (H ψ)).trans
    (add_le_add hP ((abs_sub_le (F (actualForcing u r φ)) (F (actualForcing u r ψ)) (H ψ)).trans
      (add_le_add hQ' hModel)))
  exact ⟨hf,hfi,hTri.trans_eq (add_assoc _ _ _).symm⟩

/-- The upper bootstrap and the original finite schedule suffice for
a strictly positive projected difference once its material projection
error is paid. The selected angle uses the actual entry line modulo π. -/
theorem on_stopped_paths :
    ∃ sEnt > 0, ∃ M > 0, ∃ c > 0, M*c < 1/4 ∧ c < 4/M ∧
    ∀ {q K a₀ C₀ : ℝ} (u : ℝ → VortexState), 3 ≤ q → a₀ < 0 → 16 ≤ K → 0 < C₀ →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∀ ap A B U Csched : ℝ, 0 < ap → 0 ≤ A → 0 ≤ B → 0 ≤ U → 0 ≤ Csched →
    ∀ᶠ L : ℝ in atTop, ∀ k N : ℕ, ∀ te S T δ : ℝ, 0 ≤ te → sEnt ≤ S → δ ≤ 1/64 →
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      ∀ (Ω : ℝ → Plane → ℝ) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (θ : ℝ) (φQ : ℝ → ℝ),
      CurrentAdjacentData q L δ ap T te S k N Ω μ →
      let ψ := MaterialReceiverSectionPhase.relative μ k te θ φQ
      (∃ v ∈ Icc psiMinus psiPlus, ∃ m : ℤ, ψ=v+(m:ℝ)*Real.pi) →
      let b := c*Real.log (D q L k)
      let s₀ := te/tau q L k
      let w := ReferenceBox.width q L k
      let ε := epsilon q L k
      ∀ pₜ pᵩ : ℝ → Shape, ContinuousOn pₜ (Icc (0:ℝ) S) → ContinuousOn pᵩ (Icc (0:ℝ) S) →
      MapsTo pₜ (Icc (0:ℝ) S) smallSaddleBox → MapsTo pᵩ (Icc (0:ℝ) S) smallSaddleBox →
      (∀ s ∈ Icc (0:ℝ) S, |(pᵩ s).2.1| ≤ B*w) →
      (∀ s ∈ Icc (0:ℝ) (min b S), |(pₜ s).1-1| ≤ A*w*(s₀+s) ∧ |(pₜ s).2.2| ≤ A*w) →
      let a := fun t => effectiveRate (pₜ t) (pᵩ t)
      (∀ s ∈ Icc (0:ℝ) (min b S), weight a s*|(pₜ s).2.1-(pᵩ s).2.1| ≤ U*ε) →
      ContinuousOn a (Icc (0:ℝ) S) ∧ IntegrableOn a (Icc 0 S) ∧
      (∀ s ∈ Icc (0:ℝ) S, lambda/2 ≤ a s ∧ a s ≤ M) ∧
      (ContinuousOn (contribution q L te N k μ (φQ te)) (Icc (0:ℝ) S) →
       ContinuousOn (contribution q L te N k μQ (φQ te)) (Icc (0:ℝ) S) →
       ∀ P : ℝ, Weighted a (error q L te N k μ μQ u θ (φQ te)) S P → P ≤ mStar/16 →
       let g := signal q L te N k μ μQ φQ
       let value := ∫ s in 0..S, weight a s*g s
       ContinuousOn g (Icc (0:ℝ) S) ∧ IntervalIntegrable (fun s => weight a s*g s) volume 0 S ∧
       |value-H ψ| ≤ mStar/4 ∧ 3*mStar/4 ≤ value ∧ value ≤ 1+mStar/4) := by
  obtain ⟨sEnt,hEnt,M,hM,c,hc,hMc,hc4,hModel⟩ := StoppedReceiverEffectiveRate.signed_on_hierarchy
  refine ⟨sEnt,hEnt,M,hM,c,hc,hMc,hc4,?_⟩
  intro q K a₀ C₀ u hq ha hK hC₀ hSource ap A B U Csched hap hA hB hU hCs
  have hm := ReceiverShootingPhaseInterval.properties.1
  filter_upwards [hModel u hq ha hK hC₀ hSource A B U Csched hA hB hU hCs,
    MaterialReceiverSectionPhase.on_schedule lambda_pos hq hap hC₀.le hCs (by positivity : 0 < mStar/16),
    eventually_gt_atTop (0:ℝ)] with L hSigned hPhase hL
  intro k N te S T δ hte hS hδ hSchedule Ω μ μQ θ φQ hLine
  dsimp only
  rintro ⟨v,hv,m,hψ⟩ pₜ pᵩ hp hq' hTp hQp hQuiet hAbs hBoot
  let a := fun s => effectiveRate (pₜ s) (pᵩ s)
  let ψ := MaterialReceiverSectionPhase.relative μ k te θ φQ
  let r := timeRatio q L k
  have hS0 := hEnt.le.trans hS
  obtain ⟨hCont,hInt,hRates,hFi,_,hVal,_,_⟩ :=
    hSigned k N te S v hte hS hv hSchedule pₜ pᵩ hp hq' hTp hQp hQuiet hAbs hBoot
  refine ⟨hCont,hInt,hRates,?_⟩
  intro hT hQ P hP hPaid
  have hRate := (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=S))).mono
    (fun s hs => (hRates s (Ioo_subset_Icc_self hs)).1)
  have hPhaseBd := hPhase ha hSource hte hS0 hδ hSchedule hLine θ φQ a hInt hRate
  obtain ⟨hF,hH⟩ := MaterialReceiverSectionPhase.at_mod_pi u r ψ v m hψ
  have hValue : |(∫ s in 0..S, weight a s*actualForcing u r ψ s)-H ψ| ≤ mStar/8 := by
    rw [hF,hH]
    exact hVal
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds lambda_pos
  have hw := (hWeight (s0:=0) (r:=0) hS0 le_rfl le_rfl zero_le_one a hInt hRate).1
  obtain ⟨hG,hGI,hPrice⟩ := transfer ha hSource hL hS0 μ μQ θ φQ a hw hT hQ hP hPhaseBd hValue
  have hErr := hPrice.trans (by linarith only [hPaid] : P+mStar/16+mStar/8 ≤ mStar/4)
  obtain ⟨hLo,hHi⟩ := ReceiverShootingPhaseInterval.properties.2.2.2.2.2.2.2 v hv
  rw [←hH] at hLo hHi
  exact ⟨hG,hGI,hErr,by linarith only [(abs_le.mp hErr).1,hLo],by linarith only [(abs_le.mp hErr).2,hHi]⟩

end EulerLean.Patch.MaterialReceiverSignedProjection
