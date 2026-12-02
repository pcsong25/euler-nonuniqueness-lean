import EulerLean.Patch.BootstrapDonorImpulse
import EulerLean.Patch.BootstrapStageMaterial
import EulerLean.Patch.BootstrapOutgoingPairGeometry
import EulerLean.Patch.SourceBoxNeutralCost

/-! The two signed neutral-pair products in the Taylor remainder of
(5.5). The compact stages retain their uniform diameter. The outgoing
pair estimate grows linearly in the original physical elapsed time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorCost
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedNeutralUpperC1
open scoped ENNReal
variable {q L H t:ℝ} {N n:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

theorem core (hg:Regime C B r h H) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H) (i:Fin 4) :
    let μ:=canonicalTags h mode n i t
    ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μ) (d q L n)→μ x=0 := by
  have g:=(BootstrapStageMaterial.geometry hg hArc hcone mode ht).2
  have hr:=mul_le_of_le_one_left (d_pos q L n).le (g.upper n hn)
  exact (g.core n hn i).mono fun _ hx ho=>hx (fun hi=>ho
    (Metric.closedBall_subset_closedBall (by linarith only [hr,d_pos q L n]) hi))

theorem chart (hg:Regime C B r h H) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H)
    (hs:inStage q L N n H C.hStar C.Rout (tags h) mode .chart t) :
    groupedCost (canonicalTags h mode) n t≤52*(d q L n)^2 := by
  have hp (i:Fin 4):=BootstrapArcMaterial.probability_at hg mode ht n i
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hc:=BootstrapChartMaterial.source_box_of_chart hU hδ ((hg.2.2.choose_spec.2.1.2.2 mode n hn t ht).2.2.2.2.1 hs).1
  rw [←BootstrapChartMaterial.canonical_axes h hg.1 mode n ht1] at hc
  exact (SourceBoxNeutralCost.bound (d_pos q L n) (fun i=>canonicalTags h mode n i t)
    (fun i=>(hp i).1 1) (fun i=>(hp i).1 ⊤) (fun i=>(hp i).2.1) (fun i=>(hp i).2.2.1)
    (core hg hArc hcone mode hn ht) hc).2.2.2.2.2.2.2

private theorem variance_sum (hg:Regime C B r h H) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H) :
    (∑i:Fin 4,variance (canonicalTags h mode n i t))≤4*(d q L n)^2 := by
  have each (i:Fin 4):variance (canonicalTags h mode n i t)≤(d q L n)^2:=by
    let μ:=canonicalTags h mode n i t
    obtain ⟨hp,hpos,hmass,_⟩:=BootstrapArcMaterial.probability_at hg mode ht n i
    have hcore:=core hg hArc hcone mode hn ht i
    have hI:=(PairVariance.integrable_centered_moments (hp ⊤) hcore (center μ)).2.2
    have hh:∀ᵐx∂(volume:Measure Plane),μ x*‖x-center μ‖^2≤μ x*(d q L n)^2:=by
      filter_upwards [hcore,hpos] with x hx hx0
      by_cases hb:x∈Metric.closedBall (center μ) (d q L n)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hb) 2) hx0
      · simp only [show μ x=0 from hx hb,zero_mul,le_refl]
    have hh':=integral_mono_ae hI ((memLp_one_iff_integrable.mp (hp 1)).mul_const _) hh
    simpa only [μ,variance,integral_mul_const,hmass,one_mul] using hh'
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)).trans_eq (by simp)

private theorem products {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {n:ℕ} {t d A B:ℝ}
    (hA:0≤A)
    (hpair:let b:=fun i=>center (μ n i t)
      ‖GeneralPairs.d₁ b‖≤A ∧ ‖GeneralPairs.d₂ b‖≤A ∧ ‖GeneralPairs.q b‖≤B)
    (hvar:(∑i:Fin 4,variance (μ n i t))≤4*d^2) :
    groupedCost μ n t≤2*A*(B/2+A)+4*d^2 := by
  let b:=fun i=>center (μ n i t)
  let c:=SourceRigidResidual.mean b
  have hM (m:Plane) (he:‖m-c‖=‖GeneralPairs.q b‖/2) (u:Plane) (hu:‖u‖≤A) :
      ‖u‖*(‖m-c‖+‖u‖)≤A*(B/2+A):=by
    apply mul_le_mul hu _ (by positivity) hA
    rw [he]
    exact add_le_add (div_le_div_of_nonneg_right hpair.2.2 (by norm_num)) hu
  have h1:GeneralPairs.m₁ b-c=GeneralPairs.q b/2:=by
    dsimp only [c,GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂,SourceRigidResidual.mean,Vortex.centroid];ring
  have h2:GeneralPairs.m₂ b-c=-(GeneralPairs.q b/2):=by
    dsimp only [c,GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂,SourceRigidResidual.mean,Vortex.centroid];ring
  exact (add_le_add (add_le_add (hM _ (by rw [h1,norm_div];norm_num) _ hpair.1)
    (hM _ (by rw [h2,norm_neg,norm_div];norm_num) _ hpair.2.1)) hvar).trans_eq (by ring)

theorem arc (hg:Regime C B r h H) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (ht:t∈Icc (0:ℝ) H) (hs:inStage q L N n H C.hStar C.Rout (tags h) 1 .arc t) :
    groupedCost (canonicalTags h 1) n t≤(12*r.Cstar^2+4)*(d q L n)^2 := by
  obtain ⟨te,_,hit⟩:=hs.2.2.1
  have hn:=hs.2.1.le
  have hb:=(hg.2.2.choose_spec.2.1.2.2 1 n hn t ht).2.2.2.2.2.1 hs te hit
  have hdist:=(hg.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hb.1).2.1
  let b:=BootstrapFinitePair.centers h 1 n t
  let dₙ:=d q L n
  have hd:=d_pos q L n
  have he (i j:Fin 4):centered h 1 n t i-centered h 1 n t j=dₙ⁻¹ • (b i-b j):=by
    simp only [centered,b,dₙ,smul_sub];abel
  have hlen (i j:Fin 4):‖b i-b j‖≤2*r.Cstar*dₙ:=by
    have hh:=hdist i j
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),←div_eq_inv_mul] at hh
    exact (div_le_iff₀ hd).mp hh
  have hqv:GeneralPairs.q b=((b 0-b 1)+(b 2-b 3))/2:=by
    dsimp only [GeneralPairs.q,GeneralPairs.m₁,GeneralPairs.m₂];ring
  have hqB:‖GeneralPairs.q b‖≤2*r.Cstar*dₙ:=by
    rw [hqv,norm_div];norm_num only [Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hlen 0 1) (hlen 2 3)))
      (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
  have hc:0<r.Cstar:=hg.2.1.2.2.2.2.1
  have hsame:(fun i=>center (canonicalTags h 1 n i t))=b:=funext fun i=>integral_congr_ae
    ((BootstrapArcMaterial.probability_at hg 1 ht n i).2.2.2.mono fun _ hx=>congrArg (fun v:ℝ=>v • _) hx)
  apply (products (A:=2*r.Cstar*dₙ) (B:=2*r.Cstar*dₙ) (by positivity [hd])
    (by dsimp only;rw [hsame];exact ⟨hlen 0 2,hlen 1 3,hqB⟩) (variance_sum hg hArc hcone 1 hn ht)).trans_eq
  ring

theorem pair (hg:Regime C B r h H) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hn:n≤N) (ht:t∈Icc (0:ℝ) H) {te:ℝ} (hte:te≤t)
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some te) :
    groupedCost (canonicalTags h 1) n t≤
      (2*C.C₀*C.Kout+12)*(d q L n)^2+2*C.C₀*Gamma q L n*(t-te) := by
  have g:=SourceCanonicalCompanionSharp.pair_geometry hg hArc hcone hn ht hte hout
  have hs:inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t:=⟨rfl,te,hte,hout⟩
  have hqv:=((hg.2.2.choose_spec.2.1.2.2 1 n hn t ht).2.2.2.2.2.2 hs te hout).1.2.1
  have hsame:(fun i=>center (canonicalTags h 1 n i t))=BootstrapFinitePair.centers h 1 n t:=funext fun i=>
    integral_congr_ae ((BootstrapArcMaterial.probability_at hg 1 ht n i).2.2.2.mono fun _ hx=>
      congrArg (fun v:ℝ=>v • _) hx)
  have hd:=d_pos q L n
  apply (products (A:=2*d q L n) (B:=C.C₀*(C.Kout*d q L n+(Gamma q L n/d q L n)*(t-te)))
    (by positivity) (by dsimp only;rw [hsame];exact ⟨g.first.2,g.second.2,hqv⟩)
    (variance_sum hg hArc hcone 1 hn ht)).trans_eq
  field_simp [hd.ne']
  ring

def coefficient (C:Constants) (r:Reference) : ℝ :=
  max (max 52 (12*r.Cstar^2+4)) (max (2*C.C₀*C.Kout+12) (2*C.C₀))

theorem coefficient_pos (C:Constants) (r:Reference) : 0<coefficient C r :=
  (show (0:ℝ)<52 by norm_num).trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem all (hg:Regime C B r h H) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H) :
    groupedCost (canonicalTags h mode) n t≤coefficient C r*((d q L n)^2+Gamma q L n*t) := by
  let A:=coefficient C r
  have hd:=sq_nonneg (d q L n)
  have hΓ:=Gamma_pos q L n
  have hAt:0≤A:= (coefficient_pos C r).le
  have hcompact:A*(d q L n)^2≤A*((d q L n)^2+Gamma q L n*t):=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hΓ.le ht.1)) hAt
  obtain ⟨st,hst⟩:=covers (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h) mode ht.1
  cases st with
  | chart =>
    exact (chart hg hU hδ hArc hcone mode hn ht hst).trans
      ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hd).trans hcompact)
  | arc =>
    have hm:=hst.1
    subst mode
    exact (arc hg hArc hcone ht hst).trans
      ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hd).trans hcompact)
  | pair =>
    obtain ⟨rfl,te,hte,hout⟩:=hst
    have h0:=(BootstrapOutgoingPairGeometry.entry_mem hg hn hout).1
    have hlin:2*C.C₀*Gamma q L n*(t-te)≤A*(Gamma q L n*t):=by
      rw [mul_assoc]
      exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (mul_le_mul_of_nonneg_left (sub_le_self t h0) hΓ.le) (mul_nonneg hΓ.le (sub_nonneg.mpr hte)) hAt
    exact ((pair hg hArc hcone hn ht hte hout).trans (add_le_add
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hd) hlin)).trans_eq (mul_add _ _ _).symm

end EulerLean.Patch.BootstrapDonorCost
