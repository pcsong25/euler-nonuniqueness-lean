import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.BootstrapPositiveSection

/-! While the triggered receiver is active, the signed provisional
lower bound and its actual effective rate force the source's logarithmic
clock. The elapsed time starts at the measured donor outgoing section. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapActiveClock
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapChartMaterial SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open scoped Topology

private theorem shape_mem {q L t : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq} {C : Constants}
    (h3 : 3 ≤ q) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (mode : Fin 2)
    (ht : t ∈ Icc (0:ℝ) 1) (hc : InChart C h mode n t) :
    (action q L n (canonicalTags h mode) t,unstable q L n (canonicalTags h mode) t,
      stable q L n (canonicalTags h mode) t) ∈ smallSaddleBox := by
  obtain ⟨_,hu,hv,hUb,hVb,hAb,_⟩ := hc
  unfold action unstable stable
  rw [canonical_axes h h3 mode n ht]
  change ContinuousUnstableObservable.value _ = _ at hu
  change CanonicalQuietStopMonitorsC1.stableValue _ = _ at hv
  rw [hu,hv]
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hAb.trans hδ)
  exact ⟨⟨by linarith only [hlo],by linarith only [hhi]⟩,
    by simpa only [mem_Icc,neg_div] using abs_le.mp (hUb.trans hU),
    by simpa only [mem_Icc,neg_div] using abs_le.mp (hVb.trans hδ)⟩

private theorem log_bound {a : ℝ → ℝ} {D S ε cw hStar : ℝ} (hS : 0 ≤ S) (hcw : 0 < cw)
    (hε : 0 < ε) (hh : 0 < hStar) (ha : IntervalIntegrable a volume 0 S)
    (hl : ∀ u ∈ Icc (0:ℝ) S, lambda/2 ≤ a u)
    (hw : cw/2*ε ≤ CurrentWeightedDifferenceIntegral.weight a S*D) (hD : D ≤ hStar) :
    (lambda/2)*S ≤ Real.log (2*hStar/cw)+Real.log (1/ε) := by
  let I := ∫ u in 0..S,a u
  have hI : (lambda/2)*S ≤ I := by
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using
      intervalIntegral.integral_mono_on hS (f:=fun _ : ℝ => lambda/2) intervalIntegrable_const ha hl
  have he : Real.exp I*(cw/2*ε) ≤ hStar := by
    have h := mul_le_mul_of_nonneg_left hw (Real.exp_pos I).le
    change Real.exp I*(cw/2*ε) ≤ Real.exp I*(Real.exp (-I)*D) at h
    rw [←mul_assoc (Real.exp I) (Real.exp (-I)) D,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h
    exact h.trans hD
  have hp := mul_pos (half_pos hcw) hε
  have hlog := Real.log_le_log (Real.exp_pos I) ((le_div_iff₀ hp).mpr he)
  rw [Real.log_exp] at hlog
  calc
    _ ≤ I := hI
    _ ≤ Real.log (hStar/(cw/2*ε)) := hlog
    _ = Real.log (2*hStar/cw)+Real.log (1/ε) := by
      rw [show hStar/(cw/2*ε)=(2*hStar/cw)*(1/ε) by field_simp,
        Real.log_mul (div_pos (mul_pos (by norm_num) hh) hcw).ne' (one_div_pos.mpr hε).ne']

theorem eventually_log_bound {q : ℝ} (h3 : 3 ≤ q) (C : Constants) (B : BootstrapRegimeComparison.Constants)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (hRef : 0 ≤ C.BRef) :
    ∀ᶠ L : ℝ in atTop, ∀ {H te S : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq} {r : Reference},
      Regime C B r h H → n < N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      B.sEnt ≤ S → te+tau q L n*S ≤ H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (te+tau q L n*S) →
      (lambda/2)*S ≤ Real.log (2*C.hStar/B.cw)+ell q L n := by
  obtain ⟨K,hK,hcoef⟩ := SourceSaddleRateDifference.exists_bound
  have hK0 := zero_le_one.trans hK
  filter_upwards [ReferenceBox.eventually_all_small h3 (mul_nonneg hK0 hRef)
    (by norm_num : 0 < (1:ℝ)/16)] with L hsmall
  intro H te S N n hq h r hg hn hdonor hlate hend hchart
  have geometry := hg.2.2.choose_spec.2.1
  have hB := hg.2.2.choose_spec.2.2.1
  have h0 := hB.2.2.2.2.2.2.2.2.1.le.trans hlate
  obtain ⟨Φ,G,huse⟩ := current_weighted_guards hg hsmall.1 hn
  obtain ⟨hat,hrate,hquiet,_,hweighted,hterm⟩ := huse hdonor h0 hend hchart
  have hte : te ∈ Icc (0:ℝ) H := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar)
    (Rout:=C.Rout) geometry.1.1 (tags h) (N-(n+1))).2 te (by simpa [outgoing,hn] using hdonor)
  have hτ := tau_pos q L n
  have hclock : (te+tau q L n*S-te)/tau q L n=S := by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hI := hat.2.2.1
  rw [hclock] at hI
  have ha : IntervalIntegrable (nativeRate h n te) volume 0 S := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr
    exact hI.congr_fun (fun s hs => hrate s hs) measurableSet_Icc
  apply log_bound h0 hB.1 (epsilon_pos hsmall.1 q n) hg.2.1.1.2.2.1 ha _
    (hweighted S ⟨hlate,le_rfl⟩).1 (hterm hlate)
  intro s hs
  let t := time te (tau q L n) s
  have hprefix : t ≤ te+tau q L n*S := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
  have ht : t ∈ Icc (0:ℝ) H := ⟨add_nonneg hte.1 (mul_nonneg hτ.le hs.1),hprefix.trans hend⟩
  have hboth (mode : Fin 2) :
      inStage q L N n H C.hStar C.Rout (tags h) mode .chart t := by
    fin_cases mode
    · exact Or.inl rfl
    · obtain hbad | ⟨hn',hb⟩ := hchart
      · exact Or.inl hbad
      · exact Or.inr ⟨hn',fun ts hit => hprefix.trans (hb ts hit)⟩
  have hb (mode : Fin 2) := shape_mem h3 hU hδ mode ⟨ht.1,ht.2.trans geometry.1.2⟩
    ((geometry.2.2 mode n hn.le t ht).2.2.2.2.1 (hboth mode)).1
  apply (hcoef _ (hb 1) _ (hb 0)).2.2.2
  exact (mul_le_mul_of_nonneg_left (hquiet s hs) hK0).trans
    (by simpa only [mul_assoc] using (hsmall.2 n).le)

end EulerLean.Patch.BootstrapActiveClock
