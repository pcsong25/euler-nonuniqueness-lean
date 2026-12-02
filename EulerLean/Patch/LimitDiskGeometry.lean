import EulerLean.Patch.CommonInitialDatum

/-!
# Genuine limiting-disk disjointness and unbounded hierarchy heights

Source PDF72, geometric and outside-Linfinity parts of Proposition6.8.
One retained strict subsequence and the actual finite-cutoff open-disk
separation imply disjoint limiting interiors by persistence of strict
radius margins. Primary Haar circle nullity also gives null intersection
of closed disks. No limiting separation certificate is a premise.

The actual fixed hierarchy gives the literal height Gamma/(pi*a^2).
Its exact exponential formula has the source exponent -11*delta on d.
An elementary exponential lower bound proves unbounded heights for ONE
fixed L>0. On each separated limiting open disk the actual signed raw
infinite datum equals its literal signed height, with all other terms
proved zero before summing. Positive measure of a positive-tag disk then
contradicts any genuine finite essential bound. Cancellation of opposite
signs is excluded by actual interior disjointness, not by an unsigned
substitute datum or an assumed Linfinity failure.

Actual shooting families, initial chart bounds and origin-only
accumulation remain separate; this is not the full Proposition6.8.
-/

noncomputable section
namespace EulerLean.Patch.LimitDiskGeometry
open Set Filter MeasureTheory
open scoped Topology

theorem disjoint_limits {r:ℕ→ℝ} {c:ℕ→ℕ→Fin 4→Plane} {b:ℕ→Fin 4→Plane}
    {σ:ℕ→ℕ} (hσ:StrictMono σ)
    (hc:∀n j,Tendsto (fun N=>c (σ N) n j) atTop (𝓝 (b n j)))
    (hd:∀N n j m k,n≤N → m≤N → (n,j)≠(m,k) →
      Disjoint (Metric.ball (c N n j) (r n)) (Metric.ball (c N m k) (r m))) :
    ∀n j m k,(n,j)≠(m,k) → Disjoint (Metric.ball (b n j) (r n)) (Metric.ball (b m k) (r m)):=by
  intro n j m k hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx':dist x (b n j)<r n:=Metric.mem_ball.mp hx
  have hy':dist x (b m k)<r m:=Metric.mem_ball.mp hy
  have hnx:∀ᶠN in atTop,dist x (c (σ N) n j)<r n:=
    (tendsto_order.mp (tendsto_const_nhds.dist (hc n j))).2 _ hx'
  have hmy:∀ᶠN in atTop,dist x (c (σ N) m k)<r m:=
    (tendsto_order.mp (tendsto_const_nhds.dist (hc m k))).2 _ hy'
  obtain ⟨N,hN⟩:=(hnx.and (hmy.and
    ((hσ.tendsto_atTop.eventually (eventually_ge_atTop n)).and
      (hσ.tendsto_atTop.eventually (eventually_ge_atTop m))))).exists
  exact Set.disjoint_left.mp (hd (σ N) n j m k hN.2.2.1 hN.2.2.2 hne)
    (Metric.mem_ball.mpr hN.1) (Metric.mem_ball.mpr hN.2.1)

def height (q L:ℝ) (n:ℕ):ℝ:=Scales.Gamma q L n/(Real.pi*(Scales.a q L n)^2)

theorem height_exponential (q L:ℝ) (n:ℕ):
    height q L n=Real.pi⁻¹*Real.exp (L*(2*Scales.M q+11*Scales.delta q*(1+Scales.rho q*(n:ℝ)^2))):=by
  have ha:Scales.a q L n=Real.exp (-Scales.M q*L-L*(1+Scales.rho q*(n:ℝ)^2)*(1+Scales.E q)):=by
    rw [Scales.a_eq_etaStar_mul_rpow,Scales.etaStar,Scales.d_rpow_eq_exp,←Real.exp_add]
    congr 1
    ring
  rw [height,Scales.Gamma_eq_exp,ha,←Real.exp_nat_mul]
  calc
    _ = Real.pi⁻¹ * (Real.exp (-L*(Scales.beta q+Scales.nu q*(n:ℝ)^2)) /
        Real.exp ((2:ℝ)*(-Scales.M q*L-L*(1+Scales.rho q*(n:ℝ)^2)*(1+Scales.E q)))) := by
      simp only [div_eq_mul_inv,mul_inv_rev,Nat.cast_ofNat]
      ring
    _ = _ := by
      rw [←Real.exp_sub]
      congr 1
      congr 1
      unfold Scales.nu Scales.beta Scales.E
      ring


theorem height_unbounded {q L:ℝ} (hq:3≤q) (hL:0<L) (C:ℝ):
    ∃n:ℕ,C<height q L n:=by
  let K:=L*11*Scales.delta q*Scales.rho q
  let A:=L*(2*Scales.M q+11*Scales.delta q)
  have hδ:=Scales.delta_pos hq
  have hρ:=Scales.rho_pos hq
  have hK:0<K:=by dsimp only [K]; positivity
  obtain ⟨n,hn⟩:=exists_nat_gt ((Real.pi*C-A)/K)
  have hn':Real.pi*C-A<K*(n:ℝ):=by
    have hh:Real.pi*C-A<(n:ℝ)*K:=(div_lt_iff₀ hK).mp hn
    nlinarith only [hh]
  have hsq:(n:ℝ)≤(n:ℝ)^2:=by
    simpa only [zero_add,Nat.cast_zero,zero_pow (by omega : 2≠0),sub_zero] using Scales.sq_add_sub_sq_ge 0 n
  have he:=Real.add_one_le_exp (L*(2*Scales.M q+11*Scales.delta q*(1+Scales.rho q*(n:ℝ)^2)))
  have hx:Real.pi*C<Real.exp (L*(2*Scales.M q+11*Scales.delta q*(1+Scales.rho q*(n:ℝ)^2))):=by
    have hm:=mul_le_mul_of_nonneg_left hsq hK.le
    dsimp only [A,K] at hn' hm
    nlinarith only [hn',hm,he]
  refine ⟨n,?_⟩
  rw [height_exponential,←div_eq_inv_mul]
  exact (lt_div_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using hx)


lemma translated_of_mem {η:ℝ} {c x:Plane} (hx:x∈Metric.ball c η):
    TranslatedDiskLp.density η c x=(Real.pi*η^2)⁻¹:=by
  apply DiskDensity.density_of_mem
  simpa only [Metric.mem_ball,dist_eq_norm,dist_zero_right,sub_eq_add_neg,neg_zero,add_zero] using hx

lemma translated_of_notMem {η:ℝ} {c x:Plane} (hx:x∉Metric.ball c η):
    TranslatedDiskLp.density η c x=0:=by
  apply DiskDensity.density_of_notMem
  simpa only [Metric.mem_ball,dist_eq_norm,dist_zero_right,sub_eq_add_neg,neg_zero,add_zero] using hx

theorem datum_on_disk {q L:ℝ} {b:ℕ→Fin 4→Plane}
    (hd:∀n j m k,(n,j)≠(m,k)→
      Disjoint (Metric.ball (b n j) (Scales.a q L n)) (Metric.ball (b m k) (Scales.a q L m)))
    (n:ℕ) (j:Fin 4) {x:Plane} (hx:x∈Metric.ball (b n j) (Scales.a q L n)):
    SignedHierarchyData.datum q L b x=Vortex.ConfigurationField.strength j*height q L n:=by
  classical
  have hzero (m:ℕ) (k:Fin 4) (hmk:(n,j)≠(m,k)):
      TranslatedDiskLp.density (Scales.a q L m) (b m k) x=0:=by
    apply translated_of_notMem
    exact fun hy=>Set.disjoint_left.mp (hd n j m k hmk) hx hy
  have hj:InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun m=>b m j) x=height q L n:=by
    rw [InfiniteDiskLp.density,tsum_eq_single n]
    · rw [translated_of_mem hx,height,div_eq_mul_inv]
    · intro m hm
      rw [hzero m j (by intro he; exact hm (congrArg Prod.fst he).symm),mul_zero]
  have hk (k:Fin 4) (hkj:k≠j):
      InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun m=>b m k) x=0:=by
    unfold InfiniteDiskLp.density
    calc
      _ = ∑'_m:ℕ,(0:ℝ) := by
        apply tsum_congr
        intro m
        rw [hzero m k (by intro he; exact hkj (congrArg Prod.snd he).symm),mul_zero]
      _ = 0 := tsum_zero
  unfold SignedHierarchyData.datum
  rw [Finset.sum_eq_single j]
  · rw [hj]
  · intro k hk' hkj
    rw [hk k hkj,mul_zero]
  · simp


theorem not_memLp_top {q L:ℝ} (hq:3≤q) (hL:0<L) {b:ℕ→Fin 4→Plane}
    (hd:∀n j m k,(n,j)≠(m,k)→
      Disjoint (Metric.ball (b n j) (Scales.a q L n)) (Metric.ball (b m k) (Scales.a q L m))):
    ¬MemLp (SignedHierarchyData.datum q L b) ⊤ volume:=by
  intro h
  obtain ⟨n,hn⟩:=height_unbounded hq hL (eLpNorm (SignedHierarchyData.datum q L b) ⊤ volume).toReal
  have hz:∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (b n 0) (Scales.a q L n):=by
    filter_upwards [Euler.norm_ae_le_eLpNorm_top_toReal h] with x hx
    intro hin
    have he:SignedHierarchyData.datum q L b x=height q L n:=by
      simpa [Vortex.ConfigurationField.strength] using datum_on_disk hd n 0 hin
    rw [he] at hx
    exact (not_le_of_gt hn) ((le_abs_self _).trans hx)
  have hzero:volume (Metric.ball (b n 0) (Scales.a q L n))=0:=by
    simpa only [not_not,Set.ofPred_mem_eq] using (ae_iff.mp hz)
  exact (Metric.measure_ball_pos volume (b n 0) (Scales.a_pos q L n)).ne' hzero


theorem closed_intersection_null {c d:Plane} {r s:ℝ}
    (hd:Disjoint (Metric.ball c r) (Metric.ball d s)):
    volume (Metric.closedBall c r∩Metric.closedBall d s)=0:=by
  apply measure_mono_null (t:=Metric.sphere c r∪Metric.sphere d s)
  · intro x hx
    by_cases hc:x∈Metric.sphere c r
    · exact Or.inl hc
    · by_cases hs:x∈Metric.sphere d s
      · exact Or.inr hs
      · exfalso
        have hx1:=Metric.mem_closedBall.mp hx.1
        have hx2:=Metric.mem_closedBall.mp hx.2
        have hr:dist x c<r:=lt_of_le_of_ne hx1 (by simpa only [Metric.mem_sphere] using hc)
        have hs':dist x d<s:=lt_of_le_of_ne hx2 (by simpa only [Metric.mem_sphere] using hs)
        exact Set.disjoint_left.mp hd (Metric.mem_ball.mpr hr) (Metric.mem_ball.mpr hs')
  · exact measure_union_null (MeasureTheory.Measure.addHaar_sphere volume c r) (MeasureTheory.Measure.addHaar_sphere volume d s)

end EulerLean.Patch.LimitDiskGeometry
