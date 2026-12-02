import EulerLean.Patch.EndpointFiniteMaterialJets
import EulerLean.Patch.PreservedHierarchyExteriorCosts
import EulerLean.Patch.VariableCoreMaterialWideBall
import EulerLean.Foundation.MaterialJetUncurrying

/-! Source (4.5) for the same preserved Euler tags, including both endpoints of
any physical prefix and the switching times between core-size allowances. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ClosedNonselfExteriorEstimates
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

/-- The instantaneous localization and core separation of the common stopped regime. -/
structure GeometryAt (q L δ c : ℝ) (N : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (σ : ℕ → ℝ) (t : ℝ) (Z : Plane) : Prop where
  lower : ∀ k ≤ N, c ≤ σ k
  upper : ∀ k ≤ N, σ k ≤ 1
  coarse : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
    y ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0
  separation : ∀ k ≤ N, ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
    σ k * Scales.d q L k ≤ ‖centroid (μ k i) t-centroid (μ k j) t‖
  core : ∀ k ≤ N, ∀ i : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
    y ∉ Metric.closedBall (centroid (μ k i) t) (σ k*Scales.d q L k/32) → μ k i t y=0

def analyticConstant (c : ℝ) : ℝ := 512/c^2 + (33554432/c^4 + (1179648/c^4)*(16/c)^2)

/-- Literal derivatives of the field excluding just `(k,i)`, at its actual centroid speed. -/
def At (q L c : ℝ) (N k : ℕ) (ε : Fin 4 → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (i : Fin 4) (t : ℝ) (σ : ℝ) : Prop :=
  let V := fun t => HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t)
  ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (σ*Scales.d q L k/4),
    let jet := fun p : ℝ × Plane => iteratedFDeriv ℝ n (V p.1) p.2
    ContDiffAt ℝ 1 jet (t,x) ∧
    ‖jet (t,x)‖ ≤ analyticConstant c*(16/c)^n*(n.factorial : ℝ)/(Scales.tau q L k*(Scales.d q L k)^(n-1)) ∧
    ‖fderiv ℝ jet (t,x) (1,deriv (centroid (μ k i)) t)‖ ≤
      analyticConstant c*(16/c)^n*((n+2).factorial : ℝ)/((Scales.tau q L k)^2*(Scales.d q L k)^(n-1))

private theorem enlarged_at {q L δ c : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hc : 0 < c) (hmargin : Scales.h L/2 ≤ δ) {N k : ℕ} (hk : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j| = 1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {F G : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn 3 (fun t => canonicalVelocity (Ω t)) F G)
    (hΩtr : Flow.ExactTransportOn 3 Ω Ω₀ F) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    {μinitial : ℕ → Fin 4 → Plane → ℝ} {Ymiddle : ℝ → Plane → Plane}
    (hp : PreservedMiddleFiniteHierarchy.Properties q L N ε μinitial Ymiddle Ω Ω₀ F μ μ₀)
    (σ : ℕ → ℝ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 3) (Z : Plane)
    (hg : GeometryAt q L δ c N μ σ t Z) : At q L c N k ε μ i t (σ k) := by
  classical
  let d := Scales.d q L k
  let r := σ k*d/2
  let a := centroid (μ k i) t
  let J := NonselfMaterialCentroidIndexing.indices N k i
  let w := fun p : ℕ × Fin 4 => Scales.Gamma q L p.1*ε p.2
  let V := fun p : ℝ × Plane => HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
  let b := fun p : ℕ × Fin 4 => if p.1=k then centroid (μ k p.2) t else Z+(Scales.R L p.1 : Plane)
  let s := fun p : ℕ × Fin 4 => if p.1=k then σ k*d/32 else δ*Scales.R L p.1
  let ell := fun p : ℕ × Fin 4 => if p.1=k then σ k*d/8 else max (Scales.R L k) (Scales.R L p.1)/4
  have hd : 0 < d := Scales.d_pos q L k
  have hσ := hg.lower k hk
  have hσmax := hg.upper k hk
  have hσd : 0 < σ k*d := mul_pos (hc.trans_le hσ) hd
  have hh := Scales.h_pos L
  have hM : Scales.h L*σ k/4 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left hσmax hh.le,hh,hmargin]
  have hMarginQuarter : Scales.h L/4 ≤ δ := by linarith only [hh,hmargin]
  have hrR : r ≤ δ*Scales.R L k := by
    have hdR := NonselfCentroidBallSpatial.d_le_h_mul_radius hq (Scales.L_pos_of_log_eight_le hL).le k
    have h1 := mul_le_mul_of_nonneg_right hσmax hd.le
    have h2 := mul_le_mul_of_nonneg_right hmargin (Scales.R_pos L k).le
    dsimp only [r,d] at *
    nlinarith only [h1,h2,hdR]
  have hcur := hp.2.2.2.1 t (Ioo_subset_Icc_self ht)
  have hab : a ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) :=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hcur k hk i).1 (hcur k hk i).2.1
      (hcur k hk i).2.2.1 (hcur k hk i).2.2.2 (mul_nonneg hδ (Scales.R_pos L k).le) (hg.coarse k hk i)).2.2
  have hell (p : ℕ × Fin 4) (_ : p ∈ J) : 0 < ell p := by
    dsimp only [ell]
    split
    · linarith only [hσd]
    · exact div_pos ((Scales.R_pos L k).trans_le (le_max_left _ _)) (by norm_num)
  have hcarrier (p : ℕ × Fin 4) (hpJ : p ∈ J) :
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (b p) (s p) → μ p.1 p.2 t y=0 := by
    by_cases h : p.1=k
    · simpa only [b,s,if_pos h,h,d] using hg.core k hk p.2
    · simpa only [b,s,if_neg h] using hg.coarse p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hpJ).1 p.2
  have hgap (p : ℕ × Fin 4) (hpJ : p ∈ J) : r+s p+ell p ≤ ‖a-b p‖ := by
    by_cases he : p.1=k
    · have hne := (NonselfMaterialCentroidIndexing.mem_indices.mp hpJ).2.resolve_left (not_ne_iff.mpr he)
      have hSep := hg.separation k hk i p.2 (Finset.mem_erase_of_ne_of_mem hne (Finset.mem_univ _))
      simp only [b,s,ell,if_pos he,r]
      change _ ≤ ‖centroid (μ k i) t-centroid (μ k p.2) t‖
      linarith only [hσd,show σ k*d ≤ _ from hSep]
    · let M := max (Scales.R L k) (Scales.R L p.1)
      have hR := Scales.R_pos L k
      have hM0 : 0 < M := hR.trans_le (le_max_left _ _)
      have hbase := StoppedHierarchySeparation.ball_gap hL hδ hδmax (Ne.symm he) Z a (Z+(Scales.R L p.1 : Plane))
        (Metric.closedBall_subset_closedBall (by nlinarith only [mul_nonneg hδ hR.le]) hab)
        (Metric.mem_closedBall_self (mul_nonneg hδ (Scales.R_pos L p.1).le))
      have hrM : r ≤ δ*M := hrR.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ)
      have hjM : δ*Scales.R L p.1 ≤ δ*M := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ
      have hsmall := mul_le_mul_of_nonneg_right hδmax hM0.le
      simp only [b,s,ell,if_neg he]
      change r+δ*Scales.R L p.1+M/4 ≤ _
      linarith only [hrM,hjM,hsmall,show M/2 ≤ _ from hbase,hM0]
  have hV (u : ℝ) : (fun x => ∑ p ∈ J, w p • canonicalVelocity (μ p.1 p.2 u) x) =
      (fun x => V (u,x)) := NonselfMaterialCentroidIndexing.velocity_eq q L hk ε (fun j l => μ j l u) i
  have hco : 512/(σ k)^2 ≤ analyticConstant c := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤512) (sq_pos_of_pos hc)
      (pow_le_pow_left₀ hc.le hσ 2)
    have hpos : 0 ≤ (33554432/c^4)+(1179648/c^4)*(16/c)^2 := by positivity
    exact h.trans (le_add_of_nonneg_right hpos)
  have hac0 : 0 ≤ analyticConstant c := by unfold analyticConstant; positivity
  have hB : 16/σ k ≤ 16/c := div_le_div_of_nonneg_left (by norm_num) hc hσ
  have hcoM : (33554432/c^4)+(1179648/c^4)*(16/c)^2 ≤ analyticConstant c :=
    le_add_of_nonneg_left (by positivity)
  have hτ := Scales.tau_pos q L k
  have hdPos := Scales.d_pos q L k
  have hsPos : 0 < σ k := hc.trans_le hσ
  intro n hn x hx
  let m := n-1
  have horder : m+1=n := Nat.sub_add_cancel hn
  let v := deriv (centroid (μ k i)) t
  have hx' : x ∈ Metric.ball a r := Metric.mem_ball.mpr (by
    have h := Metric.mem_closedBall.mp hx
    change dist x a ≤ σ k*d/4 at h
    dsimp only [r]
    linarith only [h,hσd])
  have hj := EndpointFiniteMaterialJets.properties_at (show 0 < r from half_pos hσd) ht hflow hΩtr hΩ1 hΩTop
    J w (fun p => μ p.1 p.2) (fun p => μ₀ p.1 p.2)
    (fun p hpJ => (hp.2.2.1 p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hpJ).1 p.2).1)
    (fun p hpJ => (hp.1 p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hpJ).1 p.2).1)
    (fun p hpJ => (hp.1 p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hpJ).1 p.2).2.1)
    (fun p hpJ => (hp.2.2.1 p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hpJ).1 p.2).2.1)
    (hp.2.2.1 k hk i).1 (hp.1 k hk i).1 (hp.1 k hk i).2.1 (hp.1 k hk i).2.2.1
    (hp.2.2.1 k hk i).2.1 b s ell hell hcarrier hgap x hx' m v
  dsimp only at hj
  simp_rw [hV] at hj
  have hnorm := VariableCoreMaterialWideBall.all_orders (by norm_num : (0:ℝ)<3) hq hL hScale hδ hδmax hc hMarginQuarter
    hk ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ σ hg.lower hg.upper (fun j hj l => (hp.2.2.1 j hj l).1)
    hp.2.1 (fun j hj l => (hp.1 j hj l).1) (fun j hj l => (hp.1 j hj l).2.1)
    (fun j hj l => (hp.1 j hj l).2.2.2.1) (fun j hj l => (hp.1 j hj l).2.2.2.2)
    (hp.1 k hk i).2.2.1 (hp.2.2.1 k hk i).2.1 t ht Z hg.coarse hab hg.separation hg.core x hx m
  have hsp := NonselfCentroidBallSpatial.bounds_on_ball hq hL hScale hδ hδmax (hc.trans_le hσ) hσmax hM
    hk ε hε (fun j l => μ j l t) (fun l => centroid (μ k l) t) i Z
    (fun j hj l => memLp_one_iff_integrable.mp (hcur j hj l).1)
    (fun j hj l => (hcur j hj l).2.2.1) (fun j hj l => (hcur j hj l).2.2.2)
    hg.coarse hab (hg.separation k hk i) (fun j _ => hg.core k hk j) le_rfl x hx
  have hjetEq := MaterialJetUncurrying.jet_eq V m
  have hC1 : ContDiffAt ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ (m+1) (fun y => V (p.1,y)) p.2) (t,x) := by
    rw [hjetEq]
    exact (continuousMultilinearCurryRightEquiv' ℝ m Plane Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp _ hj.1
  have hMat := MaterialJetUncurrying.norm_materialJacobian_eq V m (t,x) (hj.1.differentiableAt (by norm_num)) v
  rw [hj.2] at hMat
  change _ = ‖iteratedFDeriv ℝ m (NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t) x‖ at hMat
  rw [horder] at hMat hC1
  refine ⟨hC1, (hsp.2.2 n hn).trans ?_, hMat.le.trans (hnorm.2.2.trans ?_)⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hco (pow_le_pow_left₀ (by positivity) hB n) (by positivity) (by positivity)) (by positivity)
  · have hban : 1 ≤ 16/c := (le_div_iff₀ hc).mpr (by linarith only [hσ,hσmax])
    have hpow : (16/c)^m ≤ (16/c)^n := pow_le_pow_right₀ hban (Nat.sub_le _ _)
    have hfac : ((m+2).factorial : ℝ) ≤ ((n+2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.add_le_add_right (Nat.sub_le n 1) 2)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul hcoM hpow (by positivity) (by positivity)) hfac (by positivity) (by positivity)

/-- The enlarged-history calculation gives the ordinary joint derivative on both
ends of the original physical interval, using only geometry at the queried time. -/
theorem preserved_at {q L δ c : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hc : 0 < c) (hmargin : Scales.h L/2 ≤ δ) {N k : ℕ} (hk : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j| = 1) (i : Fin 4)
    {Ω₀ : Plane → ℝ} {R : ℝ} {X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    {μinitial : ℕ → Fin 4 → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (hpres : PreservedHierarchyExteriorCosts.Preserves q L N ε Ω₀ R X μinitial μ)
    (σ : ℕ → ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (Z : Plane)
    (hg : GeometryAt q L δ c N (ClosedHierarchyMaterialNorm.physicalTags μ) σ t Z) :
    At q L c N k ε (ClosedHierarchyMaterialNorm.physicalTags μ) i t (σ k) := by
  obtain ⟨Ω, a, F, G, μₐ, hflow, htr, _, hp⟩ := hpres
  have hAnchor (p : ℝ≥0∞) (hm : ∀ j ≤ N, ∀ l, MemLp (μₐ j l) p volume) : MemLp a p volume := by
    apply (memLp_congr_ae hp.2.1).mpr
    exact memLp_finsetSum (Finset.range (N+1)) (fun j hj => memLp_finsetSum Finset.univ
      (fun l _ => (hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l).const_mul (Scales.Gamma q L j*ε l)))
  have hga : GeometryAt q L δ c N μ σ (1+t) Z := ⟨hg.lower,hg.upper,hg.coarse,hg.separation,hg.core⟩
  have he := enlarged_at hq hL hScale hδ hδmax hc hmargin hk ε hε i hflow htr
    (hAnchor 1 (fun j hj l => (hp.1 j hj l).1)) (hAnchor ⊤ (fun j hj l => (hp.1 j hj l).2.1))
    μ μₐ hp σ (1+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩ Z hga
  intro n hn x hx
  obtain ⟨hC,hS,hM⟩ := he n hn x hx
  let J := fun p : ℝ × Plane => iteratedFDeriv ℝ n
    (HierarchyVelocitySplitting.nonself q L N k i ε (fun m j => μ m j p.1)) p.2
  let shift := fun p : ℝ × Plane => ((1 : ℝ),(0 : Plane))+p
  have hshift : ContDiff ℝ 1 shift := contDiff_const.add contDiff_id
  have htshift : shift (t,x) = (1+t,x) := Prod.ext rfl (zero_add x)
  have hb : deriv (centroid (ClosedHierarchyMaterialNorm.physicalTags μ k i)) t = deriv (centroid (μ k i)) (1+t) :=
    deriv_comp_const_add (centroid (μ k i)) 1 t
  have hFun : (fun p : ℝ × Plane => iteratedFDeriv ℝ n (HierarchyVelocitySplitting.nonself q L N k i ε
      (fun m j => ClosedHierarchyMaterialNorm.physicalTags μ m j p.1)) p.2) = J ∘ shift := by
    funext p
    simp only [J,shift,Function.comp_apply,ClosedHierarchyMaterialNorm.physicalTags,Prod.fst_add,Prod.snd_add,zero_add]
  dsimp only
  rw [hFun]
  have hc₁ : ContDiffAt ℝ 1 J (shift (t,x)) := htshift.symm ▸ hC
  refine ⟨hc₁.comp _ hshift.contDiffAt, ?_, ?_⟩
  · simpa only [ClosedHierarchyMaterialNorm.physicalTags,Function.comp_apply,htshift,J] using hS
  · change ‖fderiv ℝ (fun p => J (((1:ℝ),(0:Plane))+p)) (t,x) (1,_)‖ ≤ _
    rw [fderiv_comp_add_left,hb]
    simpa only [Prod.fst_add,Prod.snd_add,zero_add,Prod.mk_add_mk] using hM

end EulerLean.Patch.ClosedNonselfExteriorEstimates
