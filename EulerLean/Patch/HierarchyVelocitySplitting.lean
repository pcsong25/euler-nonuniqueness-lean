import EulerLean.Patch.HierarchySharedVelocity
import EulerLean.Euler.CanonicalLogLipschitz

/-!
# Literal finite physical velocity and its nonself split

Source: PDF pages 30--32, the componentwise material estimate. Both the
current total density and every field retain all four signed components
and the inclusive physical cutoff. Genuine component kernel integrability
precedes the canonical finite-sum identity. Removing one index, or just
one component, is then exact finite algebra; no field estimate or material
derivative is supplied as an assumption. These identities can be applied
to the actual bounded finite Euler constructor, rather than assigning it
an independent velocity.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyVelocitySplitting
open Set MeasureTheory Euler
open scoped ENNReal

def configuration (q L:ℝ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (n:ℕ) (x:Plane):Plane:=
  ∑j:Fin 4,(Scales.Gamma q L n*ε j) • canonicalVelocity (μ n j) x

def density (q L:ℝ) (N:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (y:Plane):ℝ:=
  ∑n∈Finset.range (N+1),∑j:Fin 4,(Scales.Gamma q L n*ε j)*μ n j y

def total (q L:ℝ) (N:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):Plane:=
  ∑n∈Finset.range (N+1),configuration q L ε μ n x

def nonself (q L:ℝ) (N k:ℕ) (i:Fin 4) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):Plane:=
  HierarchyExteriorFiniteGradient.field q L N k ε μ x+
    ∑j∈Finset.univ.erase i,(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) x

theorem canonical_total (q L:ℝ) (N:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ)
    (h1:∀k≤N,∀j,MemLp (μ k j) 1 volume) (hTop:∀k≤N,∀j,MemLp (μ k j) ⊤ volume) (x:Plane):
    (∀k≤N,∀j,Integrable (fun y:Plane=>μ k j y • kernel (x-y)) volume) ∧
      canonicalVelocity (density q L N ε μ) x=total q L N ε μ x:=by
  have hI (k:ℕ) (hk:k≤N) (j:Fin 4):=
    integrable_vorticity_smul_kernel_of_memLp_one_top (h1 k hk j) (hTop k hk j) x
  refine ⟨hI,?_⟩
  simp only [canonicalVelocity,density,total,configuration,Finset.sum_smul,mul_smul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum]
    · simp only [integral_smul]
    · intro j _
      exact ((hI k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j).smul (ε j)).smul (Scales.Gamma q L k)
  · intro k hk
    exact integrable_finsetSum _ (fun j _=>
      ((hI k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j).smul (ε j)).smul (Scales.Gamma q L k))

theorem exterior_split (q L:ℝ) {N n k:ℕ} (hkN:k≤N) (hnk:n≠k)
    (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):
    HierarchyExteriorFiniteGradient.field q L N n ε μ x=
      HierarchySharedVelocity.field q L N n k ε μ x+configuration q L ε μ k x:=by
  have hk:k∈(Finset.range (N+1)).erase n:=Finset.mem_erase.mpr
    ⟨hnk.symm,Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)⟩
  exact (Finset.sum_erase_add ((Finset.range (N+1)).erase n)
    (fun j=>configuration q L ε μ j x) hk).symm

theorem total_split (q L:ℝ) {N k:ℕ} (hkN:k≤N) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):
    total q L N ε μ x=HierarchyExteriorFiniteGradient.field q L N k ε μ x+
      configuration q L ε μ k x:=by
  exact (Finset.sum_erase_add (Finset.range (N+1))
    (fun j=>configuration q L ε μ j x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))).symm

theorem component_split (q L:ℝ) {N k:ℕ} (hkN:k≤N) (i:Fin 4) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):
    total q L N ε μ x=(Scales.Gamma q L k*ε i) • canonicalVelocity (μ k i) x+
      nonself q L N k i ε μ x:=by
  rw [total_split q L hkN]
  have hs:=Finset.sum_erase_add Finset.univ
    (fun j:Fin 4=>(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) x) (Finset.mem_univ i)
  change _= _+(HierarchyExteriorFiniteGradient.field q L N k ε μ x+_)
  unfold configuration
  rw [←hs]
  abel

end EulerLean.Patch.HierarchyVelocitySplitting
