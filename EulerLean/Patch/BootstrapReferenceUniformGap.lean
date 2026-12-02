import EulerLean.Patch.BootstrapReferenceParameters
import EulerLean.Patch.OriginalOrdinaryArcPrefixes

/-! An absolute reference gap independent of the later outgoing radius.
The given isolated orbit and its derivative tube are retained literally.
Only its harmless upper diameter allowance is enlarged to at least four. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReferenceUniformGap
open Set Vortex ConfigurationField BootstrapRegimeGeometry Definition41

/-- The true forward positive branch has an absolute pair floor on the
same rotation-saturated tube; no compact minimum depending on K is used. -/
theorem tube_gap {hStar ext T δ : ℝ} (hext : 0 < ext) (hT : 0 ≤ T)
    (hδ : δ ≤ 1/128) {u : ℝ → VortexState}
    (hu : FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ext u)
    {y : Configuration}
    (hy : Metric.infDist y (SourceArcSetGeometry.arcSet T
      (fun s => centralState (u s).1 (u s).2)) ≤ 2*δ)
    (i j : Fin 4) (hij : i ≠ j) : (1/4:ℝ) < ‖y i-y j‖ := by
  have hStrict : Metric.infDist y (SourceArcSetGeometry.arcSet T
      (fun s => centralState (u s).1 (u s).2)) < 1/16 := by linarith
  obtain ⟨z,⟨s,hs,θ,_hθ,rfl⟩,hz⟩ :=
    (Metric.infDist_lt_iff (SourceArcSetGeometry.arcSet_nonempty hT _)).mp hStrict
  have hRef := fun a b hab =>
    OriginalOrdinaryArcPrefixes.incoming_reference_separation hext hu θ hs.1 a b hab
  simpa only [show (1/2:ℝ)/2=1/4 by norm_num] using
    OriginalOrdinaryArcPrefixes.target_tube_separation
      (ap:=1/2) (δtarget:=1/8) (by norm_num) (by norm_num)
      (by
        rw [show (1/8:ℝ)/2=1/16 by norm_num]
        simpa only [dist_eq_norm,SourceArcCenteredReference.reference,RotationNormalization.rotateConfiguration] using hz.le) hRef i j hij

/-- SAME orbit, section, radial jet and outgoing direction. -/
def widen (r : Reference) : Reference := {r with Cstar := max 4 r.Cstar}

/-- Replace only the static lower pair margin. -/
def constants (C : Constants) : Constants := {C with cstar := 1/8}

theorem valid {r : Reference} {C : Constants} (hr : r.valid C)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (ha : C.δarc ≤ 1/128) :
    (widen r).valid (constants C) := by
  obtain ⟨hp,hext,hTa,hTaT,hCstar,hg,hEntry,hRadius,hFirst,hRate,hDirection,hChart,hTube,hCone⟩ := hr
  obtain ⟨hlo,hloMax,hh,hδpos,hcs,hda,hK,hT,hCr,hCa,hCp,hCV,hCA,hCχ,hCW,hB,hc0,hC0,hε⟩ := hp
  have hp' : (constants C).positive :=
    ⟨hlo,hloMax,hh,hδpos,by norm_num [constants],hda,hK,hT,hCr,hCa,hCp,hCV,hCA,hCχ,hCW,hB,hc0,hC0,hε⟩
  refine ⟨hp',hext,hTa,hTaT,lt_of_lt_of_le (by norm_num : (0:ℝ)<4) (le_max_left _ _),
    hg,hEntry,hRadius,hFirst,hRate,hDirection,?_,?_,hCone⟩
  · intro p hpar
    exact chart_margins (C:=constants C) hU hδ (by norm_num [constants]) (le_max_left 4 r.Cstar) hpar
  · intro y hy
    obtain ⟨hGap,hDiam,hJet⟩ := hTube y hy
    refine ⟨?_,fun i j => (hDiam i j).trans ?_,hJet⟩
    · intro i j hij
      exact (show (2:ℝ)*(1/8)=1/4 by norm_num) ▸
        (tube_gap hext hT.le ha hEntry hy i j hij).le
    · change 2*r.Cstar ≤ 2*max 4 r.Cstar
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- Fix cstar=1/8 independently of K, while retaining ONE true isolated
reference before every analytic allowance and every cutoff/history. -/
theorem exists_reference {δloc hStar δstar ε : ℝ} (hlo : 0 < δloc) (hloMax : δloc < 1/64)
    (hU : 0 < hStar) (hUmax : 2*hStar ≤ 1/16) (hδ : 0 < δstar) (hδmax : δstar ≤ 1/16)
    (hε : 0 < ε) (hεmax : ε ≤ 1/16) (K : ℝ) (hK : max 1024 (4096/ε) ≤ K) :
    ∃ (r : Reference) (δarc Tplus : ℝ), 0 < δarc ∧ δarc ≤ 1/128 ∧ r.Ta < Tplus ∧
      ∀ Crot Carc Cpair CV CA Cχ CW BRef : ℝ,
        0 < Crot → 0 < Carc → 0 < Cpair → 0 < CV → 0 < CA → 0 < Cχ → 0 < CW → 0 < BRef →
        let C := BootstrapReferenceParameters.constants δloc hStar δstar (1/8) δarc K Tplus ε
          Crot Carc Cpair CV CA Cχ CW BRef
        r.valid C ∧ 4 ≤ C.c₀*C.Kout := by
  obtain ⟨r,cstar,δarc,Tplus,hcs,hcsMax,hda,hdaMax,hTa,href⟩ :=
    BootstrapReferenceParameters.exists_reference hlo hloMax hU hUmax hδ hδmax hε hεmax K hK
  refine ⟨widen r,δarc,Tplus,hda,hdaMax,hTa,?_⟩
  intro Crot Carc Cpair CV CA Cχ CW BRef hCr hCa hCp hCV hCA hCχ hCW hB
  obtain ⟨hv,hcone⟩ := href Crot Carc Cpair CV CA Cχ CW BRef hCr hCa hCp hCV hCA hCχ hCW hB
  exact ⟨valid hv hUmax hδmax hdaMax,hcone⟩

end EulerLean.Patch.BootstrapReferenceUniformGap
