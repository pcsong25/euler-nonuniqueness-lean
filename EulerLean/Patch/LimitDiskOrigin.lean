import EulerLean.Patch.LimitDiskGeometry

/-!
# Actual origin-only accumulation of the initial hierarchy disk family

Source PDF21/72. The fixed positive-L Gaussian scales R,d,a genuinely tend
to zero. Actual source-box initial configurations satisfy the true bound
norm(center-R_n e1)<=2d_n, using the existing inverse saddle chart and
rotation-invariant geometry, not a center-to-zero assumption. Along the
SAME retained subsequence, finite-cutoff bounds pass to limiting centers.
Consequently ALL four limiting CLOSED disks of every sufficiently high
index lie in any prescribed ball about zero, with one index before all
tags and points. Every nonzero point then has a neighborhood avoiding all
but finitely many disks. This is accumulation of the indexed family, not
the false assertion that the union has no interior accumulation points.

The final initial-chart application retains explicit actual finite center
formulas and the source small U bound. Actual shooting/quiet choices and
that bound from (6.11) are still separate; no full Proposition6.8 or main
nonunique pair is asserted here.
-/
noncomputable section
namespace EulerLean.Patch.LimitDiskOrigin
open Set Filter Metric MeasureTheory
open scoped Topology

lemma gaussian_tendsto_zero {c:ℝ} (hc:0<c) (A:ℝ):
    Tendsto (fun n:ℕ=>Real.exp (A-c*(n:ℝ)^2)) atTop (𝓝 0):=by
  have hh:Tendsto (fun n:ℕ=> -c*(n:ℝ)^2) atTop atBot:=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).mpr
      ((tendsto_pow_atTop (by omega : (2:ℕ)≠0)).comp tendsto_natCast_atTop_atTop)
  have ha:=tendsto_atBot_add_const_left atTop A hh
  apply Real.tendsto_exp_atBot.comp
  simpa only [sub_eq_add_neg,neg_mul] using ha

theorem tendsto_R {L:ℝ} (hL:0<L):Tendsto (Scales.R L) atTop (𝓝 0):=by
  convert gaussian_tendsto_zero hL 0 using 1
  ext n
  unfold Scales.R
  congr 1
  ring

theorem tendsto_d {q L:ℝ} (hq:3≤q) (hL:0<L):Tendsto (Scales.d q L) atTop (𝓝 0):=by
  have hr:=Scales.rho_pos hq
  have he (n:ℕ):Scales.d q L n=Real.exp (-L-(L*Scales.rho q)*(n:ℝ)^2):=by
    have hh:=Scales.d_rpow_eq_exp q L n 1
    simp only [Real.rpow_one,mul_one] at hh
    rw [hh]
    congr 1
    ring
  rw [show Scales.d q L=(fun n:ℕ=>Real.exp (-L-(L*Scales.rho q)*(n:ℝ)^2)) from funext he]
  exact gaussian_tendsto_zero (mul_pos hL hr) (-L)


theorem tendsto_a {q L:ℝ} (hq:3≤q) (hL:0<L):Tendsto (Scales.a q L) atTop (𝓝 0):=by
  have hE:=Scales.E_pos hq
  have hr:=Scales.rho_pos hq
  have he (n:ℕ):Scales.a q L n=Real.exp (-Scales.M q*L-L*(1+Scales.E q)-
      (L*Scales.rho q*(1+Scales.E q))*(n:ℝ)^2):=by
    rw [Scales.a_eq_etaStar_mul_rpow,Scales.etaStar,Scales.d_rpow_eq_exp,←Real.exp_add]
    congr 1
    ring
  rw [show Scales.a q L=(fun n:ℕ=>Real.exp (-Scales.M q*L-L*(1+Scales.E q)-
      (L*Scales.rho q*(1+Scales.E q))*(n:ℝ)^2)) from funext he]
  exact gaussian_tendsto_zero (by positivity) _

theorem centers_tendsto_zero {q L:ℝ} (hq:3≤q) (hL:0<L) {b:ℕ→Fin 4→Plane} {C:ℝ}
    (hb:∀n j,‖b n j-(Scales.R L n:Plane)‖≤C*Scales.d q L n):
    ∀j,Tendsto (fun n=>b n j) atTop (𝓝 0):=by
  intro j
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hnorm (n:ℕ):‖b n j‖≤Scales.R L n+C*Scales.d q L n:=by
    have hh:=norm_add_le (b n j-(Scales.R L n:Plane)) (Scales.R L n:Plane)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg (Scales.R_pos L n).le] at hh
    linarith only [hh,hb n j]
  have hh: Tendsto (fun n=>Scales.R L n+C*Scales.d q L n) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using (tendsto_R hL).add ((tendsto_d hq hL).const_mul C)
  exact squeeze_zero (fun n=>norm_nonneg _) hnorm hh

theorem uniform_disk_tail {r:ℕ→ℝ} {b:ℕ→Fin 4→Plane}
    (hr:Tendsto r atTop (𝓝 0)) (hb:∀j,Tendsto (fun n=>b n j) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀j,
      Metric.closedBall (b n j) (r n)⊆Metric.ball (0:Plane) ε:=by
  intro ε hε
  have hsmall (j:Fin 4):∀ᶠn in atTop,‖b n j‖+r n<ε:=by
    have hh: Tendsto (fun n=>‖b n j‖+r n) atTop (𝓝 0):=by
      simpa only [norm_zero,zero_add] using (hb j).norm.add hr
    exact (tendsto_order.mp hh).2 _ hε
  have hall:∀ᶠn in atTop,∀j:Fin 4,‖b n j‖+r n<ε:=eventually_all.mpr hsmall
  obtain ⟨N,hN⟩:=eventually_atTop.mp hall
  refine ⟨N,fun n hn j x hx=>?_⟩
  have hh:=norm_add_le (x-b n j) (b n j)
  rw [sub_add_cancel] at hh
  have hx':‖x-b n j‖≤r n:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
  rw [Metric.mem_ball,dist_zero_right]
  linarith only [hh,hx',hN n hn j]

theorem hierarchy_disk_tail {q L:ℝ} (hq:3≤q) (hL:0<L) {b:ℕ→Fin 4→Plane} {C:ℝ}
    (hb:∀n j,‖b n j-(Scales.R L n:Plane)‖≤C*Scales.d q L n):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀j,
      Metric.closedBall (b n j) (Scales.a q L n)⊆Metric.ball (0:Plane) ε:=
  uniform_disk_tail (tendsto_a hq hL) (centers_tendsto_zero hq hL hb)


theorem finite_bound_to_limit {q L C:ℝ} {c:ℕ→ℕ→Fin 4→Plane} {b:ℕ→Fin 4→Plane}
    {σ:ℕ→ℕ} (hσ:StrictMono σ)
    (hc:∀n j,Tendsto (fun N=>c (σ N) n j) atTop (𝓝 (b n j)))
    (hb:∀N n j,n≤N→‖c N n j-(Scales.R L n:Plane)‖≤C*Scales.d q L n):
    ∀n j,‖b n j-(Scales.R L n:Plane)‖≤C*Scales.d q L n:=by
  intro n j
  apply le_of_tendsto ((hc n j).sub_const (Scales.R L n:Plane)).norm
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop n)] with N hN
  exact hb (σ N) n j hN

theorem hierarchy_tail_of_finite {q L C:ℝ} (hq:3≤q) (hL:0<L)
    {c:ℕ→ℕ→Fin 4→Plane} {b:ℕ→Fin 4→Plane} {σ:ℕ→ℕ} (hσ:StrictMono σ)
    (hc:∀n j,Tendsto (fun N=>c (σ N) n j) atTop (𝓝 (b n j)))
    (hb:∀N n j,n≤N→‖c N n j-(Scales.R L n:Plane)‖≤C*Scales.d q L n):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀j,
      Metric.closedBall (b n j) (Scales.a q L n)⊆Metric.ball (0:Plane) ε:=
  hierarchy_disk_tail hq hL (finite_bound_to_limit hσ hc hb)


theorem source_initial_chart_bound (q L:ℝ) (n:ℕ) {U:ℝ} (hU:|U|≤1/16) (θ:ℝ) (j:Fin 4):
    ‖((Scales.R L n:Plane)+(Scales.d q L n) • Vortex.CenteredGeometry.configuration 1 U 0 θ 0 j)-
      (Scales.R L n:Plane)‖≤2*Scales.d q L n:=by
  have hh:‖Vortex.CenteredGeometry.configuration 1 U 0 θ 0 j‖≤2:=
    (Vortex.CenteredGeometry.source_box_geometry 1 U 0 θ 0 (by norm_num) hU (by norm_num) (by norm_num)).2.1 j
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (Scales.d_pos q L n).le]
  exact (mul_le_mul_of_nonneg_left hh (Scales.d_pos q L n).le).trans_eq (mul_comm _ _)

theorem origin_tail_of_initial_chart {q L:ℝ} (hq:3≤q) (hL:0<L)
    {c:ℕ→ℕ→Fin 4→Plane} {b:ℕ→Fin 4→Plane} {σ:ℕ→ℕ} (hσ:StrictMono σ)
    (hc:∀n j,Tendsto (fun N=>c (σ N) n j) atTop (𝓝 (b n j)))
    {U θ:ℕ→ℕ→ℝ} (hU:∀N n,n≤N→|U N n|≤1/16)
    (hchart:∀N n j,n≤N→c N n j=(Scales.R L n:Plane)+
      (Scales.d q L n) • Vortex.CenteredGeometry.configuration 1 (U N n) 0 (θ N n) 0 j):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀j,
      Metric.closedBall (b n j) (Scales.a q L n)⊆Metric.ball (0:Plane) ε:=by
  apply hierarchy_tail_of_finite hq hL hσ hc (C:=2)
  intro N n j hn
  rw [hchart N n j hn]
  exact source_initial_chart_bound q L n (hU N n hn) (θ N n) j


theorem only_origin_family_accumulation {r:ℕ→ℝ} {b:ℕ→Fin 4→Plane}
    (htail:∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀j,
      Metric.closedBall (b n j) (r n)⊆Metric.ball (0:Plane) ε):
    ∀x:Plane,x≠0→∃ε:ℝ,0<ε∧∃N:ℕ,∀n≥N,∀j,
      Disjoint (Metric.closedBall (b n j) (r n)) (Metric.ball x ε):=by
  intro x hx
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  obtain ⟨N,hN⟩:=htail (‖x‖/3) (by positivity)
  refine ⟨‖x‖/3,by positivity,N,?_⟩
  intro n hng j
  apply Set.disjoint_left.mpr
  intro y hy hyx
  have hy0:‖y‖<‖x‖/3:=by simpa only [Metric.mem_ball,dist_zero_right] using hN n hng j hy
  have hxy:‖x-y‖<‖x‖/3:=by
    simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hyx
  have hh:=norm_add_le (x-y) y
  rw [sub_add_cancel] at hh
  linarith only [hh,hxy,hy0,hn]

end EulerLean.Patch.LimitDiskOrigin
