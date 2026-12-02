import EulerLean.Patch.FiniteSignedPatchTests
import EulerLean.Patch.FiniteCoreCentroidBounds
import EulerLean.Patch.ShapeStatisticExitTime

/-!
# Actual fixed signed observable from the finite source6.7 outputs

Source PDF73–74, Proposition6.10 mechanism. ONE dimensionless Cgap is
chosen before all scales, data and cutoffs. The actual finite Euler
families transport the SAME normalized translated index-zero disks within each
finite pair; their common initial centers may vary with the cutoff.
Their current memberships, nonnegativity and masses, genuine C1 centroid
configurations, common initial centers and q-based common speed are all
derived from these actual evolutions and material transports.

The literal DeltaU=h and quiet-reference bound first prove Utrig>=3h/4,
then the genuine statistic gap. Actual source boxes and pair separation
give the uniform matching bound. The SAME Cgap defines the literal
isolation radius and the positive lower observation time. The source
small-support condition is ONE fixed radius before ALL cutoffs. Actual
finite material decomposition and higher-level carriers prove background
cancellation; no aggregate background-zero or pairing assertion is input.

A fixed finite spatial net, actual signed smooth bump localization and
primary finite pigeonhole extraction produce ONE real C_c-infinity test
and ONE infinite strict subsequence. Its pairing with the ORIGINAL
vorticity difference is integrable and at least the positive Gamma,
without an absolute value. Observation times remain the ORIGINAL times
in the proved common positive-time interval.

This is a genuine consequence of the explicitly supplied source6.7
finite families and their material/source-box/support/exit conclusions.
Those instability families are not constructed by this module. No
isolated centroid, statistic gap, trig-U lower bound, centroid jet,
uniform velocity, test, positive time or signed pairing oracle is input.
The fixed scale data correspond to one already chosen large L and are
never changed with the cutoff. The sequence enumerates physical cutoffs
N=n+1, so its literal material sum has range(n+2); the source requires
positive cutoffs for which the two branches share their index-zero disks. This
is a fixed cofinal reindexing, not a phase or datum retuning. No main
nonuniqueness claim is made.
-/

noncomputable section
namespace EulerLean.Patch.SourceFixedObservable
open Set Filter MeasureTheory Vortex Intrinsic Euler Compactness
open LocalizedSignedPatchTest FiniteCoreCentroidBounds
open scoped Topology ENNReal

def centers (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (i : Fin 4) : Plane := ∫x,μ i t x • x

lemma trig_U_lower {d h : ℝ} {b c : Fin 4 → Plane}
    (hΔ : ActualSaddle.U (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)-
      ActualSaddle.U (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)=h)
    (href : ShapeStatistic.statistic d c ≤ h/4) :
    3*h/4 ≤ ActualSaddle.U (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b) := by
  have hc : |ActualSaddle.U (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)| ≤
      ShapeStatistic.statistic d c := by rw [ShapeStatistic.statistic_eq_max]; exact le_max_left _ _
  have hh := neg_le_abs (ActualSaddle.U (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c))
  linarith

lemma gap_of_difference {d h : ℝ} {b c : Fin 4 → Plane}
    (hΔ : ActualSaddle.U (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)-
      ActualSaddle.U (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)=h)
    (href : ShapeStatistic.statistic d c ≤ h/4) :
    h/2 ≤ |ShapeStatistic.statistic d b-ShapeStatistic.statistic d c| := by
  have hU := trig_U_lower hΔ href
  have hb : ActualSaddle.U (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b) ≤
      ShapeStatistic.statistic d b :=
    (le_abs_self _).trans (by rw [ShapeStatistic.statistic_eq_max]; exact le_max_left _ _)
  exact (by linarith : h/2 ≤ ShapeStatistic.statistic d b-ShapeStatistic.statistic d c).trans (le_abs_self _)

theorem exists_constant_varying : ∃ C : ℝ,0 < C ∧ ∀ {d c₀ h Γ η q M : ℝ} {hq₁ : 1 < q},
    0 < d → 0 < c₀ → 0 < h → 0 < Γ → 0 < η → 3 ≤ q →
    ∀ {data : Branch → ℕ → Plane → ℝ}
      (e : ∀ κ n,LagrangianEulerEvolution q hq₁ (data κ n)),
    (∀ κ n,MemLp (data κ n) 1 volume) → (∀ κ n,MemLp (data κ n) ⊤ volume) →
    (∀ κ n,(eLpNorm (data κ n) 1 volume).toReal+
      (eLpNorm (data κ n) (ENNReal.ofReal q) volume).toReal ≤ M) →
    ∀ (a : ℕ → Fin 4 → Plane) (μ : Branch → ℕ → Fin 4 → ℝ → Plane → ℝ),
    (∀ κ n i,Flow.ExactTransport (μ κ n i) (TranslatedDiskLp.density η (a n i)) (e κ n).flow) →
    ∀ (τ : ℕ → ℝ),(∀ n,τ n ∈ Icc (0 : ℝ) (1/4)) →
    (∀ κ n i j,i ≠ j → c₀*d ≤ ‖centers (μ κ n) (τ n) i-centers (μ κ n) (τ n) j‖) →
    (∀ κ n,|A (ShapeStatistic.positiveAxis d (centers (μ κ n) (τ n)))
      (ShapeStatistic.negativeAxis d (centers (μ κ n) (τ n)))-1| ≤ 1/4) →
    (∀ κ n,|ActualSaddle.U (ShapeStatistic.positiveAxis d (centers (μ κ n) (τ n)))
      (ShapeStatistic.negativeAxis d (centers (μ κ n) (τ n)))| ≤ 1/8) →
    (∀ κ n,|ActualSaddle.V (ShapeStatistic.positiveAxis d (centers (μ κ n) (τ n)))
      (ShapeStatistic.negativeAxis d (centers (μ κ n) (τ n)))| ≤ 1/8) →
    (∀ n,ActualSaddle.U (ShapeStatistic.positiveAxis d (centers (μ Branch.trig n) (τ n)))
        (ShapeStatistic.negativeAxis d (centers (μ Branch.trig n) (τ n)))-
      ActualSaddle.U (ShapeStatistic.positiveAxis d (centers (μ Branch.quiet n) (τ n)))
        (ShapeStatistic.negativeAxis d (centers (μ Branch.quiet n) (τ n)))=h) →
    (∀ n,ShapeStatistic.statistic d (centers (μ Branch.quiet n) (τ n)) ≤ h/4) →
    (∀ n i,centers (μ Branch.trig n) (τ n) i ∈ Metric.closedBall (1 : Plane) (1/4)) →
    (∀ κ n i,∀ᵐx∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers (μ κ n) (τ n) i) (ShapeStatisticSeparation.isolationRadius c₀ d h C/8) →
        μ κ n i (τ n) x=0) →
    ∀ (ζ : Branch → ℕ → ℕ → Plane → ℝ),
    (∀ κ n,(e κ n).vorticity (τ n)=ᵐ[volume](fun x=>
      core Γ ConfigurationField.strength (fun i=>μ κ n i (τ n)) x+
        ∑ k ∈ Finset.range (n+2),if k=0 then 0 else ζ κ n k x)) →
    (∀ κ n k,k ∈ Finset.range (n+2) → k ≠ 0 →
      ∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) → ζ κ n k x=0) →
    ∃ t₀ : ℝ,0 < t₀ ∧ ∃ φ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∃ σ : ℕ → ℕ,StrictMono σ ∧ ∀ n,τ (σ n) ∈ Icc t₀ (1/4) ∧
        Integrable (fun x=>φ x*((e Branch.trig (σ n)).vorticity (τ (σ n)) x-
          (e Branch.quiet (σ n)).vorticity (τ (σ n)) x)) volume ∧
        Γ ≤ ∫x,φ x*((e Branch.trig (σ n)).vorticity (τ (σ n)) x-
          (e Branch.quiet (σ n)).vorticity (τ (σ n)) x) := by
  obtain ⟨C,hC,hMatch⟩ := ShapeStatisticBounds.exists_matching_bound
  refine ⟨C,hC,?_⟩
  intro d c₀ h Γ η q M hq₁ hd hc₀ hh hΓ hη hq data e h1 hTop hM a μ htransport τ hτ
    hsep hA hU hV hΔ href hloc hs ζ hmaterial hhigh
  let δ := ShapeStatisticSeparation.isolationRadius c₀ d h C
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδc : δ ≤ c₀*d/16 := min_le_left _ _
  have hδh : δ ≤ h*d/(32*C) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  have htone (n : ℕ) : τ n ∈ Icc (0 : ℝ) 1 := ⟨(hτ n).1,(hτ n).2.trans (by norm_num)⟩
  let b (κ : Branch) (n : ℕ) := centers (μ κ n) (τ n)
  have hgap (n : ℕ) : h/2 ≤ |ShapeStatistic.statistic d (b Branch.trig n)-
      ShapeStatistic.statistic d (b Branch.quiet n)| := gap_of_difference (hΔ n) (href n)
  have hL (n : ℕ) := hMatch hd hc₀ (b Branch.trig n) (b Branch.quiet n)
    (hsep Branch.trig n) (hsep Branch.quiet n) (hA Branch.trig n) (hU Branch.trig n) (hV Branch.trig n)
    (hA Branch.quiet n) (hU Branch.quiet n) (hV Branch.quiet n)
  have hiso (n : ℕ) : ∃ i,∀ j,ConfigurationField.strength j=ConfigurationField.strength i →
      δ ≤ dist (b Branch.trig n i) (b Branch.quiet n j) := by
    have hi := ShapeStatisticSeparation.exists_isolated_of_statistic_gap hd hC
      (hsep Branch.trig n) (by nlinarith [mul_pos hc₀ hd] : 2*δ < c₀*d)
      (by
        calc
          C/d*δ ≤ C/d*(h*d/(32*C)) := mul_le_mul_of_nonneg_left hδh (div_pos hC hd).le
          _ = h/32 := by field_simp
          _ < h/2 := by linarith) (hgap n) (hL n)
    obtain ⟨i,hi⟩ := hi
    exact ⟨i,fun j hj=>by simpa only [dist_eq_norm,b] using (hi j hj).le⟩
  have hsepδ (n : ℕ) (i j : Fin 4) (hne : ConfigurationField.strength j ≠ ConfigurationField.strength i) :
      δ ≤ dist (b Branch.trig n i) (b Branch.trig n j) := by
    have hij : i ≠ j := by intro he; subst j; exact hne rfl
    have hdist := hsep Branch.trig n i j hij
    rw [dist_eq_norm]
    nlinarith [mul_pos hc₀ hd]
  have hprops (κ : Branch) (n : ℕ) (i : Fin 4) :=
    tag_properties (e κ n) hη (a n i) (htransport κ n i) (htone n)
  have htail (κ : Branch) (n : ℕ) : ∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) →
      (e κ n).vorticity (τ n) x-core Γ ConfigurationField.strength (fun i=>μ κ n i (τ n)) x=0 := by
    have hall (k : ℕ) : ∀ᵐx∂(volume : Measure Plane),k ∈ Finset.range (n+2) → k ≠ 0 →
        x ∉ Metric.closedBall (0 : Plane) (1/4) → ζ κ n k x=0 := by
      by_cases hk : k ∈ Finset.range (n+2)
      · by_cases hz : k=0
        · exact Eventually.of_forall (by simp only [hz,ne_eq,not_true_eq_false,IsEmpty.forall_iff,implies_true])
        · filter_upwards [hhigh κ n k hk hz] with x hx
          exact fun _ _=>hx
      · exact Eventually.of_forall (fun _ hh=>False.elim (hk hh))
    filter_upwards [hmaterial κ n,ae_all_iff.mpr hall] with x hx hrows
    intro hxo
    have hz : (∑ k ∈ Finset.range (n+2),if k=0 then 0 else ζ κ n k x)=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      split_ifs with h0
      · rfl
      · exact hrows k hk h0 hxo
    rw [hx,hz,add_zero,sub_self]
  let g (κ : Branch) (n : ℕ) (x : Plane) := (e κ n).vorticity (τ n) x-
    core Γ ConfigurationField.strength (fun i=>μ κ n i (τ n)) x
  have hg (κ : Branch) (n : ℕ) : Integrable (g κ n) volume :=
    (memLp_one_iff_integrable.mp ((e κ n).vorticity_l1.memLp _ (htone n))).sub
      (integrable_core (Γ:=Γ) (ε:=ConfigurationField.strength) (fun i=>(hprops κ n i).1))
  have hdecomp (κ : Branch) (n : ℕ) : (e κ n).vorticity (τ n)=ᵐ[volume]
      (fun x=>core Γ ConfigurationField.strength (fun i=>μ κ n i (τ n)) x+g κ n x) := by
    exact Eventually.of_forall (fun x=>by dsimp only [g]; ring)
  have heps : ∀ i : Fin 4,ConfigurationField.strength i^2=1 := by
    intro i
    fin_cases i <;> norm_num [ConfigurationField.strength]
  obtain ⟨φ,hφ,hcφ,σ,hσ,hAll⟩ := FiniteSignedPatchTests.fixed_signed_test hδ hδ1 hΓ.le heps
    (fun n i=>(hprops Branch.trig n i).1) (fun n i=>(hprops Branch.quiet n i).1)
    (fun n i=>(hprops Branch.trig n i).2.1) (fun n i=>(hprops Branch.quiet n i).2.1)
    (fun n i=>(hprops Branch.trig n i).2.2) (hs Branch.trig) (hs Branch.quiet)
    (hg Branch.trig) (hg Branch.quiet) (htail Branch.trig) (htail Branch.quiet)
    (hdecomp Branch.trig) (hdecomp Branch.quiet) hloc hsepδ hiso
  have hExt (κ : Branch) (n : ℕ) := exists_configuration hq (e κ n) (h1 κ n) (hTop κ n)
    (hM κ n) hη (a n) (htransport κ n)
  choose B hBC hBi hBval hBD hBS using hExt
  have htime (n : ℕ) : 0 < speed q M ∧ 0 < h*d/(4*C*speed q M) ∧
      h*d/(4*C*speed q M) ≤ τ n := by
    have hBt := hBval Branch.trig n (τ n) (htone n)
    have hBq := hBval Branch.quiet n (τ n) (htone n)
    apply ShapeStatisticExitTime.positive_time_of_gap (hτ n).1 hd hC hh
      ((hBi Branch.trig n).trans (hBi Branch.quiet n).symm)
    · intro t ht
      exact hBD Branch.trig n t ⟨ht.1,ht.2.trans (htone n).2⟩
    · intro t ht
      exact hBD Branch.quiet n t ⟨ht.1,ht.2.trans (htone n).2⟩
    · intro t ht
      exact hBS Branch.trig n t ⟨ht.1,ht.2.trans (htone n).2⟩
    · intro t ht
      exact hBS Branch.quiet n t ⟨ht.1,ht.2.trans (htone n).2⟩
    · rw [hBt,hBq]
      exact hgap n
    · rw [hBt,hBq]
      exact hL n (Equiv.refl _) (fun _=>rfl)
  refine ⟨h*d/(4*C*speed q M),(htime 0).2.1,φ,hφ,hcφ,σ,hσ,?_⟩
  intro n
  exact ⟨⟨(htime (σ n)).2.2,(hτ (σ n)).2⟩,hAll n⟩

theorem exists_constant : ∃ C : ℝ,0 < C ∧ ∀ {d c₀ h Γ η q M : ℝ} {hq₁ : 1 < q},
    0 < d → 0 < c₀ → 0 < h → 0 < Γ → 0 < η → 3 ≤ q →
    ∀ {data : Branch → ℕ → Plane → ℝ}
      (e : ∀ κ n,LagrangianEulerEvolution q hq₁ (data κ n)),
    (∀ κ n,MemLp (data κ n) 1 volume) → (∀ κ n,MemLp (data κ n) ⊤ volume) →
    (∀ κ n,(eLpNorm (data κ n) 1 volume).toReal+
      (eLpNorm (data κ n) (ENNReal.ofReal q) volume).toReal ≤ M) →
    ∀ (a : Fin 4 → Plane) (μ : Branch → ℕ → Fin 4 → ℝ → Plane → ℝ),
    (∀ κ n i,Flow.ExactTransport (μ κ n i) (TranslatedDiskLp.density η (a i)) (e κ n).flow) →
    ∀ (τ : ℕ → ℝ),(∀ n,τ n ∈ Icc (0 : ℝ) (1/4)) →
    (∀ κ n i j,i ≠ j → c₀*d ≤ ‖centers (μ κ n) (τ n) i-centers (μ κ n) (τ n) j‖) →
    (∀ κ n,|A (ShapeStatistic.positiveAxis d (centers (μ κ n) (τ n)))
      (ShapeStatistic.negativeAxis d (centers (μ κ n) (τ n)))-1| ≤ 1/4) →
    (∀ κ n,|ActualSaddle.U (ShapeStatistic.positiveAxis d (centers (μ κ n) (τ n)))
      (ShapeStatistic.negativeAxis d (centers (μ κ n) (τ n)))| ≤ 1/8) →
    (∀ κ n,|ActualSaddle.V (ShapeStatistic.positiveAxis d (centers (μ κ n) (τ n)))
      (ShapeStatistic.negativeAxis d (centers (μ κ n) (τ n)))| ≤ 1/8) →
    (∀ n,ActualSaddle.U (ShapeStatistic.positiveAxis d (centers (μ Branch.trig n) (τ n)))
        (ShapeStatistic.negativeAxis d (centers (μ Branch.trig n) (τ n)))-
      ActualSaddle.U (ShapeStatistic.positiveAxis d (centers (μ Branch.quiet n) (τ n)))
        (ShapeStatistic.negativeAxis d (centers (μ Branch.quiet n) (τ n)))=h) →
    (∀ n,ShapeStatistic.statistic d (centers (μ Branch.quiet n) (τ n)) ≤ h/4) →
    (∀ n i,centers (μ Branch.trig n) (τ n) i ∈ Metric.closedBall (1 : Plane) (1/4)) →
    (∀ κ n i,∀ᵐx∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers (μ κ n) (τ n) i) (ShapeStatisticSeparation.isolationRadius c₀ d h C/8) →
        μ κ n i (τ n) x=0) →
    ∀ (ζ : Branch → ℕ → ℕ → Plane → ℝ),
    (∀ κ n,(e κ n).vorticity (τ n)=ᵐ[volume](fun x=>
      core Γ ConfigurationField.strength (fun i=>μ κ n i (τ n)) x+
        ∑ k ∈ Finset.range (n+2),if k=0 then 0 else ζ κ n k x)) →
    (∀ κ n k,k ∈ Finset.range (n+2) → k ≠ 0 →
      ∀ᵐx∂(volume : Measure Plane),x ∉ Metric.closedBall (0 : Plane) (1/4) → ζ κ n k x=0) →
    ∃ t₀ : ℝ,0 < t₀ ∧ ∃ φ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∃ σ : ℕ → ℕ,StrictMono σ ∧ ∀ n,τ (σ n) ∈ Icc t₀ (1/4) ∧
        Integrable (fun x=>φ x*((e Branch.trig (σ n)).vorticity (τ (σ n)) x-
          (e Branch.quiet (σ n)).vorticity (τ (σ n)) x)) volume ∧
        Γ ≤ ∫x,φ x*((e Branch.trig (σ n)).vorticity (τ (σ n)) x-
          (e Branch.quiet (σ n)).vorticity (τ (σ n)) x) := by
  obtain ⟨C,hC,hvarying⟩ := exists_constant_varying
  refine ⟨C,hC,?_⟩
  intro d c₀ h Γ η q M hq₁ hd hc₀ hh hΓ hη hq data e h1 hTop hM a μ htransport
  exact hvarying hd hc₀ hh hΓ hη hq e h1 hTop hM (fun _ => a) μ htransport

end EulerLean.Patch.SourceFixedObservable
