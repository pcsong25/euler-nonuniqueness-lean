import EulerLean.Patch.BootstrapSectionDelayResidual
import EulerLean.Patch.OriginalLowerShortClockConcentration

/-! Before its own adjacent donor has arrived, the physical triggered
configuration moves a uniformly small distance in its unstable coordinate.
The short clock and its differential estimate use the same original prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDormantUnstableMargin
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales BootstrapFinitePair
open BootstrapRegimeGeometry Definition41 BootstrapSectionTimes BootstrapSectionDelayResidual
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1 BootstrapFiniteMaterial
open private ac_increment_bound from EulerLean.Patch.OriginalLowerShortClockConcentration
open private chart_past from EulerLean.Patch.BootstrapChartMaterial

theorem eventually_small {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16)
    (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T ψ:ℝ} {v:VortexState},
      Regime C B r h H → Prepared h C.BRef v ψ → n<N → T∈Icc (0:ℝ) H →
      (∀te,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → T≤te) →
      |unstable q L n (tags h 1) T|<ε := by
  let D:=|HierarchySourceStableBoundC1.stableConstant (2*C.Crot)|
  let M:=OriginalShortClockGeometry.rateConstant
  let K:=D+M
  have hD:0≤D:=abs_nonneg _
  have hM:1≤M:=OriginalShortClockGeometry.rateConstant_spec.1
  have hK:0<K:=by dsimp only [K];linarith only [hD,hM]
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩:=hr.1
  filter_upwards [BootstrapSectionDelayResidual.on_chart h3 hr C.BRef hu hδ,
    BootstrapChartClock.eventually_preentry_clock h3 C B hCs (div_pos (half_pos hε) hK),
    ReferenceBox.eventually_all_small h3 hb.le (half_pos hε),
    ReferenceBox.eventually_all_small h3 (zero_le_one:0≤(1:ℝ)) zero_lt_one] with L residual clock initial width
  intro N n hq h H T ψ v reg hp hn ht before
  have zero:=(reg.2.2.choose_spec.2.1.2.2 0 n hn.le 0 ⟨le_rfl,reg.2.2.choose_spec.2.1.1.1⟩).2.2.2.2.1 (Or.inl rfl)
  have he:=BootstrapOriginalLowerData.axes_eq h3 (BootstrapOriginalLowerData.of_prepared h3 hp hn).1 (le_refl n)
  have hzero:|unstable q L n (tags h 1) 0|<ε/2:=by
    change |ContinuousUnstableObservable.value (axes q L n (tags h 1) 0).1|<ε/2
    rw [he]
    exact (zero.2.2.2.2.1 rfl).trans_lt (initial.2 n)
  rcases ht.1.eq_or_lt with h0|hT
  · subst T
    exact hzero.trans (half_lt_self hε)
  let τ:=tau q L n
  let S:=T/τ
  let p:=shape h 1 n
  let U:=fun s=>(p s).2.1
  have hτ:0<τ:=tau_pos q L n
  have hS:0<S:=div_pos hT hτ
  have hc:=BootstrapChartClock.before_donor_chart (C:=C) (h:=h) hn before
  obtain ⟨_,box,ac,jet⟩:=residual reg hp hT ht.2 hn 1 (fun t ht'=>chart_past ht'.2 hc)
  have rate (s:ℝ) (hs:s∈Ioo (0:ℝ) S):|deriv U s|≤K:=by
    obtain ⟨ha,hu',hv⟩:=box s (Ioo_subset_Icc_self hs)
    have hA:|(p s).1-1|≤1/16:=abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
    have hU:|U s|≤1/16:=abs_le.mpr ⟨by linarith only [hu'.1],hu'.2⟩
    have hV:|(p s).2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hv.1],hv.2⟩
    have hR:|coordinateRate (p s)|≤M:=OriginalShortClockGeometry.rateConstant_spec.2 _ _ _ hA hU hV
    have hw:ReferenceBox.width q L n≤1:=by simpa only [one_mul] using (width.2 n).le
    have hmass:D*ReferenceBox.width q L n≤D:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hD
    have term:|coordinateRate (p s)*U s|≤M:=by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hU.trans (by norm_num:(1/16:ℝ)≤1)) (abs_nonneg _)).trans (by simpa only [mul_one] using hR)
    have tri:=abs_add_le (deriv U s-coordinateRate (p s)*U s) (coordinateRate (p s)*U s)
    rw [sub_add_cancel] at tri
    exact tri.trans (add_le_add ((jet s hs).trans hmass) term)
  have reach (t:ℝ) (ht':t∈Icc (0:ℝ) 1):U (t/τ)=unstable q L n (tags h 1) t:=by
    change ContinuousUnstableObservable.value (axes q L n (canonicalTags h 1) (time 0 τ (t/τ))).1=_
    rw [time,zero_add,mul_div_cancel₀ _ hτ.ne',BootstrapChartMaterial.canonical_axes h h3 1 n ht']
    rfl
  have inc:=ac_increment_bound hS.le ac rate S ⟨hS.le,le_rfl⟩
  have hs0:U 0=unstable q L n (tags h 1) 0:=by simpa only [zero_div] using reach 0 ⟨le_rfl,zero_le_one⟩
  have hst:U S=unstable q L n (tags h 1) T:=reach T ⟨ht.1,ht.2.trans reg.2.2.choose_spec.2.1.1.2⟩
  have short:S*K<ε/2:=(lt_div_iff₀ hK).mp (clock reg hn T ht before)
  have tri:=abs_add_le (U S-U 0) (U 0)
  rw [sub_add_cancel] at tri
  rw [←hst]
  have atZero:|U 0|<ε/2:=by rwa [hs0]
  linarith only [tri,inc,short,atZero]

end EulerLean.Patch.BootstrapDormantUnstableMargin
