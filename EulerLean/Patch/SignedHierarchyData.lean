import EulerLean.Patch.InfiniteDiskLp
import EulerLean.Vortex.ConfigurationField
import EulerLean.Euler.FiniteEulerStrongTransport

/-!
# Actual signed four-tag strong initial data from the fixed infinite hierarchy

Source PDF21 and Section6.3, analytic datum assembly. The signs are the
existing literal four-vortex strengths (+1,+1,-1,-1); the radii and
circulations are the SAME fixed a_n/Gamma_n for ONE L before ALL cutoffs.
The original raw finite density is explicitly a sum over n<N and all four
tags; a manuscript cutoff including n=N uses this formula at N+1.

Each actual column has its already proved raw L1/Lq sum. Genuine AE finite
sum/smul identities give the ORIGINAL signed quotient classes before
finite-sum convergence. Thus centers converging at every fixed n/tag give
strong L1 AND Lq convergence to ONE raw signed datum, with no assigned
tail/limit certificate. Uniformly bounded actual centers give genuine
compact topological support of that datum by real finite support algebra.

The center arrays and their convergence still come from the manuscript
shooting/selection step; they are not constructed here. This is not the
full Proposition6.8 or a nonunique pair. There is no disjointness, phase
retuning, per-cutoff L, PDE, flow or instability oracle in these lemmas.
-/

noncomputable section
namespace EulerLean.Patch.SignedHierarchyData
open Set Filter MeasureTheory InfiniteDiskLp
open scoped ENNReal Topology

def datum (q L:ℝ) (c:ℕ→Fin 4→Plane) (x:Plane):ℝ:=
  ∑j:Fin 4,Vortex.ConfigurationField.strength j*InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun n=>c n j) x

def finiteDatum (q L:ℝ) (N:ℕ) (c:ℕ→Fin 4→Plane) (x:Plane):ℝ:=
  ∑j:Fin 4,Vortex.ConfigurationField.strength j*TranslatedDiskLp.finiteDensity (Finset.range N)
    (Scales.a q L) (Scales.Gamma q L) (fun n=>c n j) x

theorem toLp_sum {p:ℝ≥0∞} [Fact (1≤p)] {f:Fin 4→Plane→ℝ}
    (hf:∀j,MemLp (f j) p volume):
    (memLp_finsetSum Finset.univ (fun j _=> (hf j).const_smul (Vortex.ConfigurationField.strength j))).toLp
      (fun x=>∑j:Fin 4,Vortex.ConfigurationField.strength j*f j x)=
      ∑j:Fin 4,Vortex.ConfigurationField.strength j • (hf j).toLp (f j):=by
  apply Lp.ext
  filter_upwards [(memLp_finsetSum Finset.univ (fun j _=> (hf j).const_smul (Vortex.ConfigurationField.strength j))).coeFn_toLp,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j=>Vortex.ConfigurationField.strength j • (hf j).toLp (f j)),
    ae_all_iff.mpr (fun j=>Lp.coeFn_smul (Vortex.ConfigurationField.strength j) ((hf j).toLp (f j))),
    ae_all_iff.mpr (fun j=>(hf j).coeFn_toLp)] with x hx hs hm hd
  simp only [Pi.smul_apply,smul_eq_mul] at hx
  rw [hx,hs]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm j]
  change Vortex.ConfigurationField.strength j*f j x=Vortex.ConfigurationField.strength j*((hf j).toLp (f j)) x
  rw [hd j]

theorem initial_four {p:ℝ≥0∞} (hp:1≤p) {fn:ℕ→Fin 4→Plane→ℝ} {f:Fin 4→Plane→ℝ}
    (h:∀j,Compactness.InitialLpConvergence (fun N=>fn N j) (f j) p hp):
    Compactness.InitialLpConvergence (fun N x=>∑j:Fin 4,Vortex.ConfigurationField.strength j*fn N j x)
      (fun x=>∑j:Fin 4,Vortex.ConfigurationField.strength j*f j x) p hp:=by
  have :Fact (1≤p):=⟨hp⟩
  have hm (N:ℕ):MemLp (fun x=>∑j:Fin 4,Vortex.ConfigurationField.strength j*fn N j x) p volume:=
    memLp_finsetSum Finset.univ (fun j _=>((h j).sequence_memLp N).const_mul (Vortex.ConfigurationField.strength j))
  have hl:MemLp (fun x=>∑j:Fin 4,Vortex.ConfigurationField.strength j*f j x) p volume:=
    memLp_finsetSum Finset.univ (fun j _=>(h j).limit_memLp.const_mul (Vortex.ConfigurationField.strength j))
  refine ⟨hm,hl,?_⟩
  have heN (N:ℕ):(hm N).toLp (fun x=>∑j:Fin 4,Vortex.ConfigurationField.strength j*fn N j x)=
      ∑j:Fin 4,Vortex.ConfigurationField.strength j • ((h j).sequence_memLp N).toLp (fn N j):=
    toLp_sum (fun j=>(h j).sequence_memLp N)
  have heL:hl.toLp (fun x=>∑j:Fin 4,Vortex.ConfigurationField.strength j*f j x)=
      ∑j:Fin 4,Vortex.ConfigurationField.strength j • (h j).limit_memLp.toLp (f j):=
    toLp_sum (fun j=>(h j).limit_memLp)
  have ht:=tendsto_finsetSum Finset.univ (fun j _=>(h j).tendsto.const_smul (Vortex.ConfigurationField.strength j))
  simpa only [heN,heL] using ht

theorem initial_convergence {q L:ℝ} (hq:3≤q) (hL:0<L)
    {cn:ℕ→ℕ→Fin 4→Plane} {c:ℕ→Fin 4→Plane}
    (hc:∀n j,Tendsto (fun N=>cn N n j) atTop (𝓝 (c n j))):
    Compactness.InitialLpConvergence (fun N=>finiteDatum q L N (cn N)) (datum q L c) 1 le_rfl ∧
      Compactness.InitialLpConvergence (fun N=>finiteDatum q L N (cn N)) (datum q L c)
        (ENNReal.ofReal q) (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq)):=by
  have hcol (j:Fin 4):=InfiniteDiskLp.hierarchy_initial_convergence hq hL (fun n=>hc n j)
  exact ⟨initial_four le_rfl (fun j=>(hcol j).1),
    initial_four (Euler.one_le_ofReal_of_one_lt (Euler.FiniteEulerStrongTransport.one_lt_of_three_le hq))
      (fun j=>(hcol j).2)⟩

theorem compact_datum {q L:ℝ} (hq:3≤q) (hL:0<L) {c:ℕ→Fin 4→Plane} {B:ℝ}
    (hc:∀n j,‖c n j‖≤B):HasCompactSupport (datum q L c):=by
  have hcol (j:Fin 4):HasCompactSupport (InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun n=>c n j)):=
    InfiniteDiskLp.compact_hierarchy hq hL (fun n=>hc n j)
  have hj (j:Fin 4):HasCompactSupport (fun x=>Vortex.ConfigurationField.strength j*
      InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun n=>c n j) x):=by
    convert (hcol j).smul_left (f:=fun _ : Plane=>Vortex.ConfigurationField.strength j) using 1
    funext x
    rfl
  have he:datum q L c = (fun x=>Vortex.ConfigurationField.strength 0*InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun n=>c n 0) x)+
      (fun x=>Vortex.ConfigurationField.strength 1*InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun n=>c n 1) x)+
      (fun x=>Vortex.ConfigurationField.strength 2*InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun n=>c n 2) x)+
      (fun x=>Vortex.ConfigurationField.strength 3*InfiniteDiskLp.density (Scales.a q L) (Scales.Gamma q L) (fun n=>c n 3) x):=by
    funext x
    simp only [datum,Fin.sum_univ_four,Pi.add_apply]
  rw [he]
  exact ((hj 0).add (hj 1) |>.add (hj 2) |>.add (hj 3))

theorem finiteDatum_eq_sum (q L:ℝ) (N:ℕ) (c:ℕ→Fin 4→Plane) (x:Plane):
    finiteDatum q L N c x=∑n∈Finset.range N,∑j:Fin 4,
      Vortex.ConfigurationField.strength j*(Scales.Gamma q L n*TranslatedDiskLp.density (Scales.a q L n) (c n j) x):=by
  unfold finiteDatum TranslatedDiskLp.finiteDensity
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end EulerLean.Patch.SignedHierarchyData
