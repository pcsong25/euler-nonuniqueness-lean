import EulerLean.Patch.BootstrapChartMaterial
import EulerLean.Patch.BootstrapCoarserCharts

/-! Strict half-unit separation on the closed source box. The weaker
half-unit observer radius can therefore persist on a genuine physical
neighborhood, including at the boundary of the closed box. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStrictChartGap
open Set Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair BootstrapFiniteSections
open BootstrapRegimeGeometry HierarchySourceCurrentWeightedDefectC1 CenteredGeometry Reconstruction

private theorem strict_lengths {A U V:ℝ} (θ:ℝ) (hA:|A-1|≤1/16)
    (hU:|U|≤1/16) (hV:|V|≤1/16):
    (9/16:ℝ)<‖2*(fromSaddle A U V θ).1‖ ∧ (9/16:ℝ)<‖2*(fromSaddle A U V θ).2‖:=by
  let X:=(U+V)/2
  let R:=inverseRadius A X
  have ha:=abs_le.mp hA
  have ha':0<A:=by linarith only [ha.1]
  have hx:=ChartBounds.linear_saddle_bounds U V hU hV
  have hr:=ChartBounds.inverseRadius_bounds A X hA hx.1
  have hp:=ChartBounds.radii_bounds A R hA hr
  have hb:=two_mul_radii A R ha' (inverseRadius_pos A X ha')
  have hn:(9/32:ℝ)<negativeRadius A R:=by
    have hh:=mul_le_mul_of_nonneg_right hp.1.2 (show 0≤negativeRadius A R from (by linarith only [hp.2.1]))
    nlinarith only [hh,hb,hr.1]
  have hpos:(9/32:ℝ)<positiveRadius A R:=by
    have hh:=mul_le_mul_of_nonneg_left hp.2.2 (show 0≤positiveRadius A R from (by linarith only [hp.1.1]))
    nlinarith only [hh,hb,hr.1]
  dsimp only [fromSaddle]
  rw [norm_mul,norm_mul,positive_norm,negative_norm,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  exact ⟨by change 9/16<2*positiveRadius A R;linarith only [hpos],
    by change 9/16<2*negativeRadius A R;linarith only [hn]⟩

theorem normalized {A U V:ℝ} (θ:ℝ) {ξ:Plane} (hA:|A-1|≤1/16)
    (hU:|U|≤1/16) (hV:|V|≤1/16) (hξ:‖ξ‖≤1/16)
    (i j:Fin 4) (ne:i≠j):
    (9/16:ℝ)<‖configuration A U V θ ξ i-configuration A U V θ ξ j‖:=by
  let z:=(fromSaddle A U V θ).1
  let w:=(fromSaddle A U V θ).2
  obtain ⟨hz,hw⟩:=strict_lengths θ hA hU hV
  obtain ⟨_,_,_,_,hm,hp⟩:=ChartBounds.fromSaddle_pair_bounds A U V θ hA hU hV
  have plus (v:Plane) (hv:(3/4:ℝ)≤‖v‖):(9/16:ℝ)<‖ξ+v‖:=by
    have e:=norm_sub_le (ξ+v) ξ
    rw [add_sub_cancel_left] at e
    linarith only [e,hξ,hv]
  have minus (v:Plane) (hv:(3/4:ℝ)≤‖v‖):(9/16:ℝ)<‖ξ-v‖:=by
    simpa only [sub_eq_add_neg] using plus (-v) ((norm_neg v).symm ▸ hv)
  change 9/16<‖points ξ z w i-points ξ z w j‖
  have h01:(9/16:ℝ)<‖points ξ z w 0-points ξ z w 1‖:=by
    convert hz using 2
    change (ξ/2+z)-(ξ/2-z)=2*z
    ring
  have h23:(9/16:ℝ)<‖points ξ z w 2-points ξ z w 3‖:=by
    convert hw using 2
    change (-ξ/2+w)-(-ξ/2-w)=2*w
    ring
  have h02:(9/16:ℝ)<‖points ξ z w 0-points ξ z w 2‖:=by
    convert plus (z-w) hm using 2
    change (ξ/2+z)-(-ξ/2+w)=ξ+(z-w)
    ring
  have h03:(9/16:ℝ)<‖points ξ z w 0-points ξ z w 3‖:=by
    convert plus (z+w) hp using 2
    change (ξ/2+z)-(-ξ/2-w)=ξ+(z+w)
    ring
  have h12:(9/16:ℝ)<‖points ξ z w 1-points ξ z w 2‖:=by
    convert minus (z+w) hp using 2
    change (ξ/2-z)-(-ξ/2+w)=ξ-(z+w)
    ring
  have h13:(9/16:ℝ)<‖points ξ z w 1-points ξ z w 3‖:=by
    convert minus (z-w) hm using 2
    change (ξ/2-z)-(-ξ/2-w)=ξ-(z-w)
    ring
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | assumption | rw [norm_sub_rev];assumption

theorem physical_margin {q L t:ℝ} {N k:ℕ} {hq:1<q} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2)
    (ht:t∈Icc (0:ℝ) 1) {C:Constants} (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hc:InChart C h mode k t) (i j:Fin 4) (ne:i≠j):
    (9/16:ℝ)*d q L k<‖centers h mode k t i-centers h mode k t j‖:=by
  obtain ⟨_,_,hA,hu,hv,hξ,θ,he⟩:=SourceQuietChartPaths.coordinates (BootstrapChartMaterial.source_box_of_chart hU hδ hc)
  let y:=fun i=>center (CanonicalSpatialRescaling.density (d q L k) 1 (tags h mode k i t))
  have recn:=OffsetErrors.configuration_reconstruction y
  change CenteredChart.axesCLM y=_ at he
  rw [he] at recn
  have hxy:=congrArg₂ (·-·) (congrFun recn i) (congrFun recn j)
  rw [add_sub_add_left_eq_sub] at hxy
  have hb:9/16<‖y i-y j‖:=by rw [←hxy];exact normalized θ hA hu hv hξ i j ne
  have hcen (l:Fin 4):centers h mode k t l=d q L k • y l:=by
    dsimp only [y]
    rw [normalized_center h h3 mode k l ht,smul_smul,mul_inv_cancel₀ (d_pos q L k).ne',one_smul]
    rfl
  rw [hcen,hcen,←smul_sub,norm_smul,Real.norm_of_nonneg (d_pos q L k).le,mul_comm (9/16:ℝ)]
  exact mul_lt_mul_of_pos_left hb (d_pos q L k)

theorem physical {q L t:ℝ} {N k:ℕ} {hq:1<q} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2)
    (ht:t∈Icc (0:ℝ) 1) {C:Constants} (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hc:InChart C h mode k t) (i j:Fin 4) (ne:i≠j):
    (1/2:ℝ)*d q L k<‖centers h mode k t i-centers h mode k t j‖:=
  (mul_lt_mul_of_pos_right (by norm_num : (1/2:ℝ)<9/16) (d_pos q L k)).trans (physical_margin h h3 mode ht hU hδ hc i j ne)

end EulerLean.Patch.BootstrapStrictChartGap
