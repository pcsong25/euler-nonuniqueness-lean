import EulerLean.Patch.HierarchyDiskLp
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import EulerLean.Patch.FiniteDiskBounds
import EulerLean.Scales.UniformMargins

/-!
# One actual raw infinite disk datum and convergence of moving finite cutoffs

Source PDF21(3.2)–(3.3)/Section6.3. Primary Lp series representatives
identify the literal pointwise raw disk sum with the actual Banach sum,
proving membership BEFORE its quotient identity. True finite signed sums
are similarly identified by actual AE addition and scalar multiplication.
Primary Tannery then treats the simultaneous growing cutoff and varying
centers: every fixed center converges, and the original disk norm is
center independent. There is no tail or initial-limit certificate input
of the actual hierarchy result, which discharges the abstract norm-series
criterion in BOTH L1 and Lq using the same fixed scales and SAME raw sum.

Actual all-point center bounds and the proved scale-radius bound give
pointwise zero outside one ball, then genuine compact topological support.
These are initial-data construction ingredients; the finite shooting
selection, source signed four-tag assembly and actual nonunique pair
remain separate. Neither a PDE nor a flow/selection oracle is assumed.
-/

noncomputable section
namespace EulerLean.Patch.InfiniteDiskLp
open Set Filter MeasureTheory TranslatedDiskLp
open scoped ENNReal Topology

def density (η Γ:ℕ→ℝ) (c:ℕ→Plane) (x:Plane):ℝ:=
  ∑'n,Γ n*TranslatedDiskLp.density (η n) (c n) x

theorem memLp_series {η Γ:ℕ→ℝ} {c:ℕ→Plane} {p:ℝ≥0∞} [Fact (1≤p)]
    (h:Summable (fun n=>‖Γ n • diskClass (η n) p (c n)‖)):
    ∃ hm:MemLp (density η Γ c) p volume,
      hm.toLp (density η Γ c)=∑'n,Γ n • diskClass (η n) p (c n):=by
  let f (n:ℕ):Lp ℝ p (volume:Measure Plane):=Γ n • diskClass (η n) p (c n)
  have hsum:∑'n,‖f n‖ₑ≠⊤:=tsum_enorm_ne_top_iff_summable_norm.mpr h
  have he:∀ᵐ x ∂volume,∀n,f n x=Γ n*TranslatedDiskLp.density (η n) (c n) x:=by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_smul (Γ n) (diskClass (η n) p (c n)),
      (memLp (η n) (c n) p).coeFn_toLp] with x hx hxx
    change (Γ n • diskClass (η n) p (c n)) x=_
    rw [hx]
    change Γ n*((memLp (η n) (c n) p).toLp (TranslatedDiskLp.density (η n) (c n))) x=_
    rw [hxx]
  have hraw:(∑'n,f n: Lp ℝ p (volume:Measure Plane))=ᵐ[volume]density η Γ c:=by
    filter_upwards [Lp.coeFn_tsum hsum,he] with x hx hxx
    exact hx.trans (tsum_congr (fun n=>hxx n))
  have hm:MemLp (density η Γ c) p volume:=(Lp.memLp (∑'n,f n)).ae_eq hraw
  exact ⟨hm,Lp.ext (hm.coeFn_toLp.trans hraw.symm)⟩

theorem finite_class {η Γ:ℕ→ℝ} (c:ℕ→Plane) {p:ℝ≥0∞} [Fact (1≤p)] (s:Finset ℕ):
    (memLp_finiteDensity s η Γ c p).toLp (finiteDensity s η Γ c)=
      ∑n∈s,Γ n • diskClass (η n) p (c n):=by
  apply Lp.ext
  filter_upwards [(memLp_finiteDensity s η Γ c p).coeFn_toLp,
    Lp.coeFn_fun_finsetSum s (fun n=>Γ n • diskClass (η n) p (c n)),
    ae_all_iff.mpr (fun n=>Lp.coeFn_smul (Γ n) (diskClass (η n) p (c n))),
    ae_all_iff.mpr (fun n=>(memLp (η n) (c n) p).coeFn_toLp)] with x hx hs hm hd
  rw [hx,hs]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hm n]
  change Γ n*TranslatedDiskLp.density (η n) (c n) x=Γ n*((memLp (η n) (c n) p).toLp _) x
  rw [hd n]

theorem initial_convergence {η Γ:ℕ→ℝ} {p:ℝ≥0∞} (hp:1≤p) (hfin:p≠⊤)
    (hSeries:Summable (fun n=>‖Γ n • diskClass (η n) p 0‖))
    {cn:ℕ→ℕ→Plane} {c:ℕ→Plane} (hc:∀n,Tendsto (fun N=>cn N n) atTop (𝓝 (c n))):
    Compactness.InitialLpConvergence (fun N=>finiteDensity (Finset.range N) η Γ (cn N))
      (density η Γ c) p hp:=by
  have :Fact (1≤p):=⟨hp⟩
  have hn (n:ℕ) (b:Plane):‖Γ n • diskClass (η n) p b‖=‖Γ n • diskClass (η n) p 0‖:=by
    simp only [norm_smul,norm_diskClass]
  obtain ⟨hm,he⟩:=memLp_series (by simpa only [hn] using hSeries : Summable (fun n=>‖Γ n • diskClass (η n) p (c n)‖))
  let f (N n:ℕ):Lp ℝ p (volume:Measure Plane):=if n<N then Γ n • diskClass (η n) p (cn N n) else 0
  have hterm (n:ℕ):Tendsto (fun N=>f N n) atTop (𝓝 (Γ n • diskClass (η n) p (c n))):=by
    have hh:=((continuous_class (η n) hp hfin).tendsto (c n)).comp (hc n)
    have heq:(fun N=>f N n)=ᶠ[atTop](fun N=>Γ n • diskClass (η n) p (cn N n)):=by
      filter_upwards [eventually_gt_atTop n] with N hN
      exact if_pos hN
    exact (tendsto_congr' heq).mpr (hh.const_smul (Γ n))
  have hbound:∀ᶠ N in atTop,∀n,‖f N n‖≤‖Γ n • diskClass (η n) p 0‖:=by
    filter_upwards [] with N n
    dsimp only [f]
    split_ifs
    · exact (hn n _).le
    · exact (norm_zero).trans_le (norm_nonneg _)
  have ht:=tendsto_tsum_of_dominated_convergence hSeries hterm hbound
  have hefin (N:ℕ):∑'n,f N n=∑n∈Finset.range N,Γ n • diskClass (η n) p (cn N n):=by
    rw [tsum_eq_sum (s:=Finset.range N) (fun n hn=>if_neg (by simpa only [Finset.mem_range] using hn))]
    apply Finset.sum_congr rfl
    intro n hn
    exact if_pos (Finset.mem_range.mp hn)
  refine ⟨fun N=>memLp_finiteDensity (Finset.range N) η Γ (cn N) p,hm,?_⟩
  simpa only [finite_class,he,hefin] using ht

theorem hierarchy_initial_convergence {q L:ℝ} (hq:3≤q) (hL:0<L)
    {cn:ℕ→ℕ→Plane} {c:ℕ→Plane} (hc:∀n,Tendsto (fun N=>cn N n) atTop (𝓝 (c n))):
    Compactness.InitialLpConvergence
      (fun N=>finiteDensity (Finset.range N) (Scales.a q L) (Scales.Gamma q L) (cn N))
      (density (Scales.a q L) (Scales.Gamma q L) c) 1 le_rfl ∧
    Compactness.InitialLpConvergence
      (fun N=>finiteDensity (Finset.range N) (Scales.a q L) (Scales.Gamma q L) (cn N))
      (density (Scales.a q L) (Scales.Gamma q L) c) (ENNReal.ofReal q)
        (Euler.one_le_ofReal_of_one_lt (by linarith : 1<q)):=by
  exact ⟨initial_convergence le_rfl (by simp)
    (HierarchyDiskLp.summable_hierarchy_norm_one hq hL (fun _=>0)) hc,
    initial_convergence (Euler.one_le_ofReal_of_one_lt (by linarith : 1<q)) ENNReal.ofReal_ne_top
      (HierarchyDiskLp.summable_hierarchy_norm hq hL (fun _=>0)) hc⟩

theorem zero_outside {η Γ:ℕ→ℝ} {c:ℕ→Plane} {B r:ℝ}
    (hc:∀n,‖c n‖≤B) (hη:∀n,η n≤r) (x:Plane)
    (hx:x∉Metric.closedBall (0:Plane) (B+r)):density η Γ c x=0:=by
  have hz (n:ℕ):Γ n*TranslatedDiskLp.density (η n) (c n) x=0:=by
    have he:=FiniteDiskBounds.zero_outside ({n}:Finset ℕ) η Γ c
      (fun j hj=>hc j) (fun j hj=>hη j) x hx
    simpa only [finiteDensity,Finset.sum_singleton] using he
  simp only [density,hz,tsum_zero]

theorem compact_hierarchy {q L:ℝ} (hq:3≤q) (hL:0<L) {c:ℕ→Plane} {B:ℝ}
    (hc:∀n,‖c n‖≤B):HasCompactSupport (density (Scales.a q L) (Scales.Gamma q L) c):=by
  have ha (n:ℕ):Scales.a q L n≤Scales.etaStar q L:=by
    rw [Scales.a_eq_etaStar_mul_rpow]
    apply mul_le_of_le_one_right (Scales.etaStar_pos q L).le
    exact Real.rpow_le_one (Scales.d_pos q L n).le (Scales.d_le_one hq hL.le n)
      (by linarith [Scales.E_pos hq])
  apply (isCompact_closedBall (0:Plane) (B+Scales.etaStar q L)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hout
  exact hx (zero_outside hc ha x hout)

end EulerLean.Patch.InfiniteDiskLp
