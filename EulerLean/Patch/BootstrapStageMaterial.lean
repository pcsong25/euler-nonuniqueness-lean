import EulerLean.Patch.Lemma42Definition41
import EulerLean.Patch.BootstrapFiniteMaterial

/-! The geometric estimates of Definition 4.1 for both the stored disk
tags and their jointly measurable canonical representatives. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStageMaterial
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open scoped ENNReal

theorem static {C : Constants} {r : Reference} (hv : r.valid C) (hcone : 4 ≤ C.c₀*C.Kout) :
    Lemma42StageGeometry.Static C r.orbit := by
  obtain ⟨hpos,_,_,_,_,_,_,_,_,_,_,hchart,harc,_⟩ := hv
  have hs : 0 < C.hStar := hpos.2.2.1
  have hδ : 0 < C.δstar := hpos.2.2.2.1
  have hc : 0 < C.cstar := hpos.2.2.2.2.1
  refine ⟨fun p hu hv ha hx i j hij =>
    (show C.cstar ≤ 4*C.cstar by linarith).trans ((hchart p ⟨hu,hv,ha,hx⟩).2.2.1 i j hij), ?_, hcone,
    fun y hy => (harc y hy).1⟩
  let p : FullChartSmooth.Parameters := ((1,0,0),(0,0))
  have hp : chartParameters C p := by simp [chartParameters,p,hδ.le,hs.le]
  have hl := (hchart p hp).2.2.1 0 1 (by decide)
  let z := (Reconstruction.fromSaddle 1 0 0 0).1
  have hz : ‖z‖ ≤ 3/2 := (ChartBounds.fromSaddle_pair_bounds 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)).1
  change 4*C.cstar ≤ ‖(0/2+z)-(0/2-z)‖ at hl
  simp only [zero_div,zero_add,zero_sub,sub_neg_eq_add] at hl
  linarith only [hl, norm_add_le z z, hz]

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem geometry {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    {h : Pair q L N hq} {H : ℝ} (hreg : Regime C B r h H) (hδ : C.δarc ≤ 1/128)
    (hcone : 4 ≤ C.c₀*C.Kout) (mode : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    let σ := Lemma42StageGeometry.allowance C h H mode t
    ClosedNonselfExteriorEstimates.GeometryAt q L C.δloc C.cstar N (tags h mode) σ t (reference h mode t) ∧
    ClosedNonselfExteriorEstimates.GeometryAt q L C.δloc C.cstar N (canonicalTags h mode) σ t (reference h mode t) := by
  obtain ⟨h3,hv,turn,hm,hg,_⟩ := hreg
  have hgeo := Lemma42StageGeometry.of_regime (static hv hcone) (Lemma42Definition41.entry h3 hv hδ hm hg) hg mode t ht
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans hg.1.2⟩
  have he (k : ℕ) (i : Fin 4) := ((on_unit h h3 mode).2.2 k i).2.2 t ht1
  have hb (k : ℕ) (i : Fin 4) : TransportMoment.centroid (canonicalTags h mode k i) t =
      TransportMoment.centroid (tags h mode k i) t :=
    integral_congr_ae ((he k i).mono fun x hx => congrArg (fun w : ℝ => w • x) hx)
  refine ⟨hgeo, hgeo.lower, hgeo.upper, ?_, ?_, ?_⟩
  · intro k hk i
    filter_upwards [he k i,hgeo.coarse k hk i] with x hx hprop
    rwa [hx]
  · intro k hk i j hj
    rw [hb, hb]
    exact hgeo.separation k hk i j hj
  · intro k hk i
    rw [hb]
    filter_upwards [he k i,hgeo.core k hk i] with x hx hprop
    rwa [hx]

end EulerLean.Patch.BootstrapStageMaterial
