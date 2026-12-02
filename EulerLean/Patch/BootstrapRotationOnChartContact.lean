import EulerLean.Patch.BootstrapPhysicalRotationGuard
import EulerLean.Patch.BootstrapStageMaterial
import EulerLean.Patch.BootstrapChartAllowanceUniform

/-! The CW face of the original common regime, including a first contact
known only through its earlier chart prefixes and their proved estimates. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapRotationOnChartContact
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry
open Definition41 BootstrapSectionTimes HierarchySourceCurrentWeightedDefectC1 BootstrapChartAllowanceUniform
open private chart_past from EulerLean.Patch.BootstrapChartMaterial
variable {q L:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference} {h:Pair q L N hq}

private theorem old_geometry {T t:ℝ} (reg:Regime C B r h T) (hδ:C.δstar≤1/16)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) (mode:Fin 2) {n:ℕ} (hn:n≤N)
    (ht:t∈Icc (0:ℝ) T) (hc:inStage q L N n T C.hStar C.Rout (tags h) mode .chart t):
    3/4≤action q L n (tags h mode) t ∧
    ∀i j:Fin 4,j≠i → C.cstar*d q L n≤‖centers h mode n t i-centers h mode n t j‖:=by
  have ch:=((reg.2.2.choose_spec.2.1.2.2 mode n hn t ht).2.2.2.2.1 hc).1
  obtain ⟨_,_,_,_,_,ha,_⟩:=ch
  have lower:= (abs_le.mp ha).1
  have geom:=(BootstrapStageMaterial.geometry reg hArc hcone mode ht).1
  refine ⟨?_,fun i j hij=>(mul_le_mul_of_nonneg_right (geom.lower n hn) (d_pos q L n).le).trans
    (geom.separation n hn i j (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩))⟩
  change 3/4≤Intrinsic.A _ _
  linarith only [lower,hδ]

private theorem positive_constants (hc:C.positive):0<C.cstar ∧ 0<C.CW:=by
  obtain ⟨_,_,_,_,hcs,_,_,_,_,_,_,_,_,_,hw,_⟩:=hc
  exact ⟨hcs,hw⟩

theorem on_regime {H Ccap:ℝ} (reg:Regime C B r h H) (hH:H<1) (hδ:C.δstar≤1/16)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) (out:Outputs C B h H Ccap)
    (mode:Fin 2) {n:ℕ} (hn:n≤N) (hc:inStage q L N n H C.hStar C.Rout (tags h) mode .chart H):
    ∃U∈Ioc H (1:ℝ),∀t∈Icc H U,IntervalIntegrable (rotationDefect h mode n) volume 0 (t/tau q L n) ∧
      (∫s in 0..t/tau q L n,rotationDefect h mode n s)<2*C.CW:=by
  have h0:=reg.2.2.choose_spec.2.1.1.1
  have hpos:=positive_constants reg.2.1.1
  have hτ:=tau_pos q L n
  have original:=out.1 (T:=H) ⟨h0,le_rfl⟩ hn mode hc
  let g:=C.cstar*d q L n/2
  have hg:0<g:=half_pos (mul_pos hpos.1 (d_pos q L n))
  have twice:2*g=C.cstar*d q L n:=by dsimp only [g];ring
  have old (t:ℝ) (ht:t∈Icc (0:ℝ) H):=old_geometry reg hδ hArc hcone mode hn ht (chart_past ht.2 hc)
  exact BootstrapPhysicalRotationGuard.on_right h reg.1 mode n h0 hH hg hpos.2 (fun t ht=>(old t ht).1)
    (fun t ht i j hij=>by rw [twice];exact (old t ht).2 i j hij) (original.2.2 _ ⟨div_nonneg h0 hτ.le,le_rfl⟩)

/-- No regime at H is used. The improved price, lower action and
physical separation are all derived strictly before the possible contact. -/
theorem from_prefixes {H Ccap:ℝ} (hH:0<H) (hH1:H<1) (hδ:C.δstar≤1/16)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) (mode:Fin 2) {n:ℕ} (hn:n≤N)
    (earlier:∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ Outputs C B h t Ccap ∧
      inStage q L N n t C.hStar C.Rout (tags h) mode .chart t):
    ∃U∈Ioc H (1:ℝ),∀t∈Icc H U,IntervalIntegrable (rotationDefect h mode n) volume 0 (t/tau q L n) ∧
      (∫s in 0..t/tau q L n,rotationDefect h mode n s)<2*C.CW:=by
  have zero:=(earlier 0 ⟨le_rfl,hH⟩).1
  have pos:=positive_constants zero.2.1.1
  let g:=C.cstar*d q L n/2
  have hg:0<g:=half_pos (mul_pos pos.1 (d_pos q L n))
  have twice:2*g=C.cstar*d q L n:=by dsimp only [g];ring
  have old (t:ℝ) (ht:t∈Ico (0:ℝ) H):=old_geometry (earlier t ht).1 hδ hArc hcone mode hn
    ⟨ht.1,le_rfl⟩ (earlier t ht).2.2
  refine BootstrapPhysicalRotationGuard.from_left h zero.1 mode n hH hH1 hg pos.2 (fun t ht=>(old t ht).1) ?_ ?_
  · intro t ht i j hij
    rw [twice]
    exact (old t ht).2 i j hij
  · intro t ht
    have output:=(earlier t ht).2.1.1 (T:=t) ⟨ht.1,le_rfl⟩ hn mode (earlier t ht).2.2
    exact output.2.2 _ ⟨div_nonneg ht.1 (tau_pos q L n).le,le_rfl⟩

end EulerLean.Patch.BootstrapRotationOnChartContact
