import EulerLean.Patch.BootstrapComparisonRunningErrors

/-! The open numerical guards of Definition 4.1 persist on a larger closed
physical interval. The threshold for signed growth is included at equality. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapComparisonOpenness
open Set Filter MeasureTheory Scales Vortex BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors CurrentWeightedDifferenceIntegral SourceNormalizationJetsC1
open scoped Topology

variable {q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {B:Constants} {C:BootstrapRegimeGeometry.Constants}
variable {te S s:ℝ} {Φ:Phases n} {G:Graphs n}

theorem strict_near (raw:Analytic B h te S Φ G) (hs:s∈Icc 0 S) (given:Strict C B h te s Φ G):
    ∀ᶠv in 𝓝[Icc (0:ℝ) S] s,Strict C B h te v Φ G:=by
  have e:=continuous_errors (hs.1.trans hs.2) raw s hs
  have u:=raw.2.1.fst.snd.fst s hs
  have x:ContinuousOn (impulse h te Φ) (Icc 0 S):=(continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul raw.2.1.snd.snd
  have w:=BootstrapRunningWeightedNorm.weight_continuous (hs.1.trans hs.2) raw.1 s hs
  obtain ⟨hU,hEU,hX,hE,hP,hLow,hClock⟩:=given
  let f:=fun v=>weight (rate h te n Φ) v*(diff h te Φ v).1.2.1
  have lower:∀ᶠv in 𝓝[Icc (0:ℝ) S] s,B.sEnt≤v → B.cw/2*epsilon q L n<f v:=by
    by_cases started:B.sEnt≤s
    · exact (continuousWithinAt_const.eventually_lt (w.mul u) (hLow started)).mono (fun _ hv _=>hv)
    · exact (continuousWithinAt_id.eventually_lt continuousWithinAt_const (lt_of_not_ge started)).mono
        (fun _ hv hle=>False.elim (not_le_of_gt hv hle))
  have cost (k:ℝ):ContinuousWithinAt (fun v=>k*(epsilon q L n+(eta q L n)^2)*(1+(err B h te Φ G v).1)) (Icc 0 S) s:=
    continuousWithinAt_const.mul (continuousWithinAt_const.add e.fst)
  filter_upwards [u.abs.eventually_lt continuousWithinAt_const hU,e.fst.eventually_lt continuousWithinAt_const hEU,
    (x s hs).norm.eventually_lt continuousWithinAt_const hX,e.snd.snd.eventually_lt (cost (2*B.CE)) hE,
    e.snd.fst.eventually_lt (cost (2*B.Cθ)) hP,lower,continuousWithinAt_id.eventually_lt continuousWithinAt_const hClock]
    with v h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

theorem phase_mono {U t:ℝ} (hΦ:PhaseData h n Φ U) (ht:t≤U):PhaseData h n Φ t:=by
  intro j m
  obtain ⟨hc,hi,hp⟩:=hΦ j m
  have sub:=Icc_subset_Icc (le_refl (0:ℝ)) ht
  exact ⟨hc.mono sub,hi,fun u hu=>hp u (sub hu)⟩

theorem at_of_strict {t:ℝ} (hΦ:PhaseData h n Φ t) (hG:∀v∈Icc te t,GraphData B h n G v)
    (raw:Analytic B h te ((t-te)/tau q L n) Φ G) (given:Strict C B h te ((t-te)/tau q L n) Φ G)
    (age:te/tau q L n≤B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n):At C B h n Φ G te t:=by
  obtain ⟨hu,he,hx,ha,hp,hl,hc⟩:=given
  exact ⟨hΦ,hG,raw.1,raw.2.1,raw.2.2,hu.le,he.le,hx.le,ha.le,hp.le,fun he=>(hl he).le,hc.le,age⟩

theorem right_interval {d H U:ℝ} (hd:d≤H) (hU:H<U) {P:ℝ→Prop}
    (near:∀ᶠt in 𝓝[Icc d U] H,P t):∃V∈Ioc H U,∀t∈Icc H V,P t:=by
  obtain ⟨r,hr,inside⟩:=Metric.mem_nhdsWithin_iff.mp near
  let V:=min (H+r/2) U
  have hv:H<V:=lt_min (lt_add_of_pos_right _ (half_pos hr)) hU
  refine ⟨V,⟨hv,min_le_right ..⟩,?_⟩
  intro t ht
  apply inside
  refine ⟨?_,⟨hd.trans ht.1,ht.2.trans (min_le_right ..)⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith only [ht.2.trans (min_le_left (H+r/2) U),hr]

/-- `H=te` is allowed. The physical donor age and the normalized receiving
clock use the original entry. The local conclusion includes both endpoints. -/
theorem on_right {H U:ℝ} (hstart:te≤H) (hU:H<U) (hΦ:PhaseData h n Φ U)
    (hG:∀t∈Icc te U,GraphData B h n G t) (raw:Analytic B h te ((U-te)/tau q L n) Φ G)
    (given:Strict C B h te ((H-te)/tau q L n) Φ G)
    (age:te/tau q L n≤B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n):
    ∃V∈Ioc H U,∀t∈Icc H V,At C B h n Φ G te t:=by
  let s:=fun t:ℝ=>(t-te)/tau q L n
  have hτ:=tau_pos q L n
  have hm:MapsTo s (Icc te U) (Icc 0 (s U)):=fun t ht=>⟨div_nonneg (sub_nonneg.mpr ht.1) hτ.le,
    (div_le_div_iff_of_pos_right hτ).mpr (sub_le_sub_right ht.2 te)⟩
  have hs:Continuous s:=by dsimp only [s];fun_prop
  have near:=((hs.continuousWithinAt).tendsto_nhdsWithin hm).eventually
    (strict_near raw (hm ⟨hstart,hU.le⟩) given)
  apply right_interval hstart hU
  filter_upwards [near,self_mem_nhdsWithin] with t st ht
  exact at_of_strict (phase_mono hΦ ht.2) (fun v hv=>hG v ⟨hv.1,hv.2.trans ht.2⟩)
    (analytic_mono raw (hm ht).2) st age

end EulerLean.Patch.BootstrapComparisonOpenness
