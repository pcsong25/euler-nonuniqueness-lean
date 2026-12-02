import EulerLean.Patch.SignedHierarchyData
import Mathlib.Topology.Sequences

/-!
# One common extraction and literal strong datum for coarsely identical disk families

Source PDF72, the diagonal compactness/strong-datum mechanism in
Proposition6.8. Actual bounded reference centers lie in a countable
product of compact balls. PRIMARY sequential compactness yields ONE
strict index before ALL scale indices and four tags. If the triggered
centers agree below their finest scale, the SAME extraction gives the
same center limits in BOTH families without retuning any center or phase.

The growing physical cutoff is retained literally as sigma(N)+1, including
its finest scale. Genuine Tannery convergence uses the actual summable
fixed-hierarchy disk norms; no small-tail or data-limit certificate is an
input of exists_same_datum. The output is ONE explicit raw signed datum,
compactly supported and in BOTH L1 and Lq, with strong convergence of BOTH
original selected families. One fixed L is chosen before the extraction.

These are analytic initial-family criteria. The actual finite cascade and
shooting families have not been constructed. Disjoint limiting disks,
origin-only accumulation and the datum being outside L-infinity are still
separate source6.8 obligations; this module does not certify the full named
proposition or construct a nonunique Euler pair.
-/

noncomputable section
namespace EulerLean.Patch.CommonInitialDatum
open Set Filter MeasureTheory TranslatedDiskLp InfiniteDiskLp
open scoped Topology ENNReal

theorem exists_common {B:ℝ} {c:ℕ→ℕ→Fin 4→Plane}
    (hc:∀N n j,‖c N n j‖≤B):
    ∃σ:ℕ→ℕ,StrictMono σ ∧ ∃b:ℕ→Fin 4→Plane,
      (∀n j,‖b n j‖≤B) ∧ ∀n j,Tendsto (fun N=>c (σ N) n j) atTop (𝓝 (b n j)):=by
  let X:=Metric.closedBall (0:Plane) B
  let :CompactSpace X:=isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Plane) B)
  let f (N:ℕ):ℕ→Fin 4→X:=fun n j=>⟨c N n j,by simpa only [X,Metric.mem_closedBall,dist_zero_right] using hc N n j⟩
  obtain ⟨b,σ,hσ,hconv⟩:=CompactSpace.tendsto_subseq f
  refine ⟨σ,hσ,fun n j=>(b n j:Plane),fun n j=>?_,fun n j=>?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using (show (b n j:Plane)∈Metric.closedBall (0:Plane) B from (b n j).property)
  · have hh:=((continuous_apply j).comp (continuous_apply n)).tendsto b |>.comp hconv
    exact continuous_subtype_val.tendsto (b n j) |>.comp hh

theorem exists_two_families {B:ℝ} {c d:ℕ→ℕ→Fin 4→Plane}
    (hc:∀N n j,‖c N n j‖≤B)
    (he:∀N n,n<N → ∀j,d N n j=c N n j):
    ∃σ:ℕ→ℕ,StrictMono σ ∧ ∃b:ℕ→Fin 4→Plane,
      (∀n j,‖b n j‖≤B) ∧
      (∀n j,Tendsto (fun N=>c (σ N) n j) atTop (𝓝 (b n j))) ∧
      ∀n j,Tendsto (fun N=>d (σ N) n j) atTop (𝓝 (b n j)):=by
  obtain ⟨σ,hσ,b,hb,hconv⟩:=exists_common hc
  refine ⟨σ,hσ,b,hb,hconv,?_⟩
  intro n j
  have heq:(fun N=>d (σ N) n j)=ᶠ[atTop](fun N=>c (σ N) n j):=by
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop n)] with N hN
    exact he (σ N) n hN j
  exact (tendsto_congr' heq).mpr (hconv n j)

theorem initial_convergence_cutoff {η Γ:ℕ→ℝ} {p:ℝ≥0∞} (hp:1≤p) (hfin:p≠⊤)
    {K:ℕ→ℕ} (hK:Tendsto K atTop atTop)
    (hSeries:Summable (fun n=>‖Γ n • diskClass (η n) p 0‖))
    {cn:ℕ→ℕ→Plane} {c:ℕ→Plane} (hc:∀n,Tendsto (fun N=>cn N n) atTop (𝓝 (c n))):
    Compactness.InitialLpConvergence (fun N=>finiteDensity (Finset.range (K N)) η Γ (cn N))
      (density η Γ c) p hp:=by
  have :Fact (1≤p):=⟨hp⟩
  have hn (n:ℕ) (b:Plane):‖Γ n • diskClass (η n) p b‖=‖Γ n • diskClass (η n) p 0‖:=by
    simp only [norm_smul,norm_diskClass]
  obtain ⟨hm,he⟩:=memLp_series (by simpa only [hn] using hSeries : Summable (fun n=>‖Γ n • diskClass (η n) p (c n)‖))
  let f (N n:ℕ):Lp ℝ p (volume:Measure Plane):=if n<K N then Γ n • diskClass (η n) p (cn N n) else 0
  have hterm (n:ℕ):Tendsto (fun N=>f N n) atTop (𝓝 (Γ n • diskClass (η n) p (c n))):=by
    have hh:=((continuous_class (η n) hp hfin).tendsto (c n)).comp (hc n)
    have heq:(fun N=>f N n)=ᶠ[atTop](fun N=>Γ n • diskClass (η n) p (cn N n)):=by
      filter_upwards [hK.eventually (eventually_gt_atTop n)] with N hN
      exact if_pos hN
    exact (tendsto_congr' heq).mpr (hh.const_smul (Γ n))
  have hbound:∀ᶠ N in atTop,∀n,‖f N n‖≤‖Γ n • diskClass (η n) p 0‖:=by
    filter_upwards [] with N n
    dsimp only [f]
    split_ifs
    · exact (hn n _).le
    · exact (norm_zero).trans_le (norm_nonneg _)
  have ht:=tendsto_tsum_of_dominated_convergence hSeries hterm hbound
  have hefin (N:ℕ):∑'n,f N n=∑n∈Finset.range (K N),Γ n • diskClass (η n) p (cn N n):=by
    rw [tsum_eq_sum (s:=Finset.range (K N)) (fun n hn=>if_neg (by simpa only [Finset.mem_range] using hn))]
    apply Finset.sum_congr rfl
    intro n hn
    exact if_pos (Finset.mem_range.mp hn)
  refine ⟨fun N=>memLp_finiteDensity (Finset.range (K N)) η Γ (cn N) p,hm,?_⟩
  simpa only [finite_class,he,hefin] using ht


theorem hierarchy_convergence_cutoff {q L:ℝ} (hq:3≤q) (hL:0<L) {K:ℕ→ℕ}
    (hK:Tendsto K atTop atTop) {cn:ℕ→ℕ→Fin 4→Plane} {c:ℕ→Fin 4→Plane}
    (hc:∀n j,Tendsto (fun N=>cn N n j) atTop (𝓝 (c n j))):
    Compactness.InitialLpConvergence (fun N=>SignedHierarchyData.finiteDatum q L (K N) (cn N))
      (SignedHierarchyData.datum q L c) 1 le_rfl ∧
      Compactness.InitialLpConvergence (fun N=>SignedHierarchyData.finiteDatum q L (K N) (cn N))
        (SignedHierarchyData.datum q L c) (ENNReal.ofReal q)
        (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq)):=by
  have h1 (j:Fin 4):=initial_convergence_cutoff le_rfl (by simp) hK
    (HierarchyDiskLp.summable_hierarchy_norm_one hq hL (fun _=>0)) (fun n=>hc n j)
  have hqj (j:Fin 4):=initial_convergence_cutoff
    (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq)) ENNReal.ofReal_ne_top hK
    (HierarchyDiskLp.summable_hierarchy_norm hq hL (fun _=>0)) (fun n=>hc n j)
  exact ⟨SignedHierarchyData.initial_four le_rfl h1,
    SignedHierarchyData.initial_four (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq)) hqj⟩

theorem exists_same_datum {q L B:ℝ} (hq:3≤q) (hL:0<L) {c d:ℕ→ℕ→Fin 4→Plane}
    (hc:∀N n j,‖c N n j‖≤B) (he:∀N n,n<N → ∀j,d N n j=c N n j):
    ∃σ:ℕ→ℕ,StrictMono σ ∧ ∃b:ℕ→Fin 4→Plane,
      (∀n j,‖b n j‖≤B) ∧ HasCompactSupport (SignedHierarchyData.datum q L b) ∧
      MemLp (SignedHierarchyData.datum q L b) 1 volume ∧
      MemLp (SignedHierarchyData.datum q L b) (ENNReal.ofReal q) volume ∧
      (Compactness.InitialLpConvergence
        (fun N=>SignedHierarchyData.finiteDatum q L (σ N+1) (c (σ N)))
        (SignedHierarchyData.datum q L b) 1 le_rfl ∧
        Compactness.InitialLpConvergence
          (fun N=>SignedHierarchyData.finiteDatum q L (σ N+1) (c (σ N)))
          (SignedHierarchyData.datum q L b) (ENNReal.ofReal q)
          (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq))) ∧
      (Compactness.InitialLpConvergence
        (fun N=>SignedHierarchyData.finiteDatum q L (σ N+1) (d (σ N)))
        (SignedHierarchyData.datum q L b) 1 le_rfl ∧
        Compactness.InitialLpConvergence
          (fun N=>SignedHierarchyData.finiteDatum q L (σ N+1) (d (σ N)))
          (SignedHierarchyData.datum q L b) (ENNReal.ofReal q)
          (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq))):=by
  obtain ⟨σ,hσ,b,hb,hcσ,hdσ⟩:=exists_two_families hc he
  have hK:Tendsto (fun N=>σ N+1) atTop atTop:=
    tendsto_atTop_mono (fun N=>Nat.le_succ (σ N)) hσ.tendsto_atTop
  have hC:=hierarchy_convergence_cutoff hq hL hK hcσ
  have hD:=hierarchy_convergence_cutoff hq hL hK hdσ
  exact ⟨σ,hσ,b,hb,SignedHierarchyData.compact_datum hq hL hb,hC.1.limit_memLp,hC.2.limit_memLp,hC,hD⟩

end EulerLean.Patch.CommonInitialDatum
