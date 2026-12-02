import EulerLean.Patch.Definition41
import EulerLean.Vortex.SourceSectionConeMargins
import EulerLean.Vortex.SourceSectionRateTube

/-! Simultaneous construction of the static reference data on pp. 28–29.
The initial chart and cone opening are fixed before the section radius.
The same isolated orbit, first crossing, direction and tube are retained
for every subsequent choice of positive bootstrap allowances. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReferenceParameters
open Set Vortex ConfigurationField BootstrapRegimeGeometry Definition41

def constants (δloc hStar δstar cstar δarc K Tplus ε Crot Carc Cpair CV CA Cχ CW BRef : ℝ) : Constants :=
  { δloc, hStar, δstar, cstar, δarc, Kout := K, Tplus, Crot, Carc, Cpair, CV, CA, Cχ, CW, BRef,
    c₀ := 1/8, C₀ := 32, ε₀ := ε }

theorem exists_reference {δloc hStar δstar ε : ℝ} (hlo : 0 < δloc) (hloMax : δloc < 1/64)
    (hU : 0 < hStar) (hUmax : 2*hStar ≤ 1/16) (hδ : 0 < δstar) (hδmax : δstar ≤ 1/16)
    (hε : 0 < ε) (hεmax : ε ≤ 1/16) (K : ℝ) (hK : max 1024 (4096/ε) ≤ K) :
    ∃ (r : Reference) (cstar δarc Tplus : ℝ), 0 < cstar ∧ cstar ≤ 1/8 ∧
      0 < δarc ∧ δarc ≤ 1/128 ∧ r.Ta < Tplus ∧
      ∀ Crot Carc Cpair CV CA Cχ CW BRef : ℝ,
        0 < Crot → 0 < Carc → 0 < Cpair → 0 < CV → 0 < CA → 0 < Cχ → 0 < CW → 0 < BRef →
        let C := constants δloc hStar δstar cstar δarc K Tplus ε Crot Carc Cpair CV CA Cχ CW BRef
        r.valid C ∧ 4 ≤ C.c₀*C.Kout := by
  have h1024 := (le_max_left (1024:ℝ) _).trans hK
  have hKpos : 0 < K := by linarith
  have hKε := (div_le_iff₀ hε).mp ((le_max_right (1024:ℝ) _).trans hK)
  obtain ⟨ext,hext,u,hInit,hu,hRzero,hODE,hmono,hinf,hsec⟩ :=
    GlobalOutgoing.exists_source_orbit hStar 0 hU (by linarith)
  have hentry : FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ext u :=
    ⟨hInit,hu,hRzero,hODE,hmono,hinf,hsec⟩
  have hsqrt : Real.sqrt (hStar^2+16)<5 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ hStar^2+16 by positivity),sq_nonneg (hStar-1/16)]
  have hsum : hStar+Real.sqrt (hStar^2+16)<8 := by linarith
  have hsum2 := (sq_lt_sq₀ (show 0 ≤ hStar+Real.sqrt (hStar^2+16) by positivity) (show (0:ℝ) ≤ 8 by norm_num)).mpr hsum
  have hRi : Outgoing.initialRadius hStar < 8*K^2 := by
    unfold Outgoing.initialRadius
    nlinarith only [hsum2,h1024,sq_nonneg (K-1024)]
  obtain ⟨Ta,hTa,hCross,hRjet,hg,_⟩ := hsec (8*K^2) hRi
  let Tplus := Ta+1
  have hTaT : Ta < Tplus := by dsimp only [Tplus]; linarith
  have hT := hTa.le.trans hTaT.le
  have h0 : 0 < Outgoing.g (8*K^2) := hg
  have hpath (t : ℝ) (ht : t ∈ Ioi (-ext)) := (hu t ht).2.1
  have hfree (t : ℝ) (ht : t ∈ Ioi (-ext)) := (hu t ht).1
  obtain ⟨δ₁,hδ₁,c,hc,hc₁,D,hD,htube⟩ := SourceArcSetGeometry.isolated_arc hT (neg_lt_zero.mpr hext) u hpath hfree
  obtain ⟨δ₂,hδ₂,hrate⟩ := SourceSectionRateTube.isolated (neg_lt_zero.mpr hext) hT u
    (fun t ht => ⟨hfree t ht,hpath t ht⟩) hODE h0
  let δarc := min (1/128:ℝ) (min δ₁ δ₂)
  have hdarc : 0 < δarc := lt_min (by norm_num) (lt_min hδ₁ hδ₂)
  have hd1 : δarc ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δarc ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let shifted := fun s => u (Ta+s)
  have hp (s : ℝ) (hs : s ∈ Ioi (-Ta)) : Ta+s ∈ Ioi (-ext) := by
    change -Ta < s at hs
    change -ext < Ta+s
    linarith
  have hj (s : ℝ) (hs : s ∈ Ioi (-Ta)) : HasDerivAt shifted (isolatedField (shifted s)) s := by
    have hadd : HasDerivAt (fun z : ℝ => Ta+z) 1 s := (hasDerivAt_id s).const_add Ta
    simpa only [shifted,Function.comp_def,one_smul] using (hpath (Ta+s) (hp s hs)).scomp s hadd
  have hzero := hu Ta (show Ta ∈ Ioi (-ext) from (neg_lt_zero.mpr hext).trans hTa)
  have hstate : shifted 0 = u Ta := by simp [shifted]
  obtain ⟨he,hy,hw,hyn,hwn,hyCone,hwCone,hLen⟩ := SourceSectionConeMargins.at_section
    (neg_lt_zero.mpr hTa) h1024 hε hεmax (by simpa only [mul_comm] using hKε) hj
    (fun s hs => hfree _ (hp s hs)) (hstate ▸ hzero.2.2.1) (hstate ▸ hzero.2.2.2.1)
    (hstate ▸ hzero.2.2.2.2.1) (hstate ▸ hzero.2.2.2.2.2.2.1) (hstate ▸ hCross)
  let e : Circle := ⟨OutgoingAsymptotics.outDirection shifted,mem_sphere_zero_iff_norm.mpr he⟩
  let r : Reference := ⟨u,Ta,ext,D,Outgoing.g (8*K^2),e⟩
  have hNear (s : ℝ) : SourceArcCenteredReference.reference 1 u s = r.config s := by
    funext i
    simp [SourceArcCenteredReference.reference,RotationNormalization.rotateConfiguration,Reference.config,r]
  have hrjet : SourceSectionRadius.rate (r.config Ta)=Outgoing.g (8*K^2) := by
    rw [←hNear]
    exact SourceSectionRateTube.rotated_rate 1 hzero.2.1 hzero.1 hRjet
  refine ⟨r,c,δarc,Tplus,hc,hc₁,hdarc,min_le_left _ _,hTaT,?_⟩
  intro Crot Carc Cpair CV CA Cχ CW BRef hCr hCa hCp hCV hCA hCχ hCW hB
  let C := constants δloc hStar δstar c δarc K Tplus ε Crot Carc Cpair CV CA Cχ CW BRef
  have hpos : C.positive := ⟨hlo,hloMax,hU,hδ,hc,hdarc,hKpos,hTa.trans hTaT,hCr,hCa,hCp,hCV,hCA,hCχ,hCW,hB,
    by norm_num [C,constants],by norm_num [C,constants],hε⟩
  refine ⟨⟨hpos,hext,hTa,hTaT,by dsimp only [r]; linarith,h0,hentry,?_,?_,hrjet,rfl,
    fun _ hpar => chart_margins hUmax hδmax hc₁ hD hpar,?_,?_⟩,
    show 4 ≤ (1/8:ℝ)*K by linarith⟩
  · exact (SourceSectionRadius.radius_central _ _).trans hCross
  · intro s hs
    rw [show r.config s=centralState (u s).1 (u s).2 from rfl,SourceSectionRadius.radius_central]
    exact (hmono hs.1 hTa.le hs.2).trans_eq hCross
  · intro y hy
    have h₁ := htube y (hy.trans (mul_le_mul_of_nonneg_left hd1 (by norm_num)))
    refine ⟨h₁.1,h₁.2,fun h => hrate y (hy.trans (mul_le_mul_of_nonneg_left hd2 (by norm_num))) (h.trans hd2)⟩
  · dsimp only
    rw [hstate] at hy hw hyn hwn hyCone hwCone hLen
    refine ⟨(show 4*(1/8:ℝ)*K ≤ 3*K by linarith).trans hy,(show 4*(1/8:ℝ) ≤ 1 by norm_num).trans hw,
      (div_le_iff₀ hKpos).mpr (hyn.trans (by change 6*K ≤ (32/4)*K; linarith)),hwn.trans (by norm_num [C,constants]),
      hyCone,hwCone,hLen⟩

end EulerLean.Patch.BootstrapReferenceParameters
