import EulerLean.Patch.HierarchyVelocitySplitting

/-!
# Genuine canonical self-component and finite nonself velocity

Source: PDF pages 31--32, the material-gradient self-interaction split.
Bochner integral homogeneity identifies the original canonical convolution
of c*mu with c times K*mu, for every real c including negative and zero.
This scalar homogeneity does not assert unguarded finite additivity.

The finite physical velocity therefore equals K*omega plus the LITERAL
nonself field, where omega=Gamma_k*epsilon_i*mu_(k,i). For the actual
canonical total density, genuine component kernel-row integrability is
first derived from actual L1/L-infinity data, including the signed self
row. Only afterward are canonical finite linearity and the exact component
split combined. Actual total and nonself spatial AE strong measurability
are derived from the component densities by the genuine parameter-integral
measurability theorem and finite sums, with no height or regularity oracle.
No velocity decomposition, field bound, time derivative,
positivity, unit sign or PDE identity is assumed.
-/

noncomputable section
namespace EulerLean.Patch.CanonicalHierarchyComponent
open MeasureTheory Euler
open scoped ENNReal

theorem canonical_mul (c:ℝ) (μ:Plane→ℝ):
    canonicalVelocity (fun y=>c*μ y)=c • canonicalVelocity μ:=by
  funext x
  simp only [canonicalVelocity,mul_smul,integral_smul,Pi.smul_apply]

theorem total_eq_component (q L:ℝ) {N k:ℕ} (hkN:k≤N) (i:Fin 4) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):
    HierarchyVelocitySplitting.total q L N ε μ x=
      canonicalVelocity (fun y=>(Scales.Gamma q L k*ε i)*μ k i y) x+
      HierarchyVelocitySplitting.nonself q L N k i ε μ x:=by
  rw [canonical_mul,Pi.smul_apply]
  exact HierarchyVelocitySplitting.component_split q L hkN i ε μ x

theorem canonical_total_eq_component (q L:ℝ) {N k:ℕ} (hkN:k≤N) (i:Fin 4) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ)
    (h1:∀j≤N,∀l,MemLp (μ j l) 1 volume) (hTop:∀j≤N,∀l,MemLp (μ j l) ⊤ volume) (x:Plane):
    Integrable (fun y:Plane=>((Scales.Gamma q L k*ε i)*μ k i y) • kernel (x-y)) volume ∧
    canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) x=
      canonicalVelocity (fun y=>(Scales.Gamma q L k*ε i)*μ k i y) x+
      HierarchyVelocitySplitting.nonself q L N k i ε μ x:=by
  have hp:=HierarchyVelocitySplitting.canonical_total q L N ε μ h1 hTop x
  have hi:= (hp.1 k hkN i).smul (Scales.Gamma q L k*ε i)
  refine ⟨?_,hp.2.trans (total_eq_component q L hkN i ε μ x)⟩
  have he:(fun y:Plane=>((Scales.Gamma q L k*ε i)*μ k i y) • kernel (x-y))=
      (Scales.Gamma q L k*ε i) • (fun y:Plane=>μ k i y • kernel (x-y)):=by
    funext y
    rw [Pi.smul_apply,mul_smul]
  rw [he]
  exact hi


theorem total_aestronglyMeasurable (q L:ℝ) (N:ℕ) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (hμ:∀k≤N,∀j,AEStronglyMeasurable (μ k j) volume):
    AEStronglyMeasurable (HierarchyVelocitySplitting.total q L N ε μ) volume:=by
  apply Finset.aestronglyMeasurable_fun_sum (Finset.range (N+1))
  intro k hk
  apply Finset.aestronglyMeasurable_fun_sum Finset.univ
  intro j _
  exact (aestronglyMeasurable_canonicalVelocity
    (hμ k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j)).const_smul (Scales.Gamma q L k*ε j)

theorem nonself_aestronglyMeasurable (q L:ℝ) {N k:ℕ} (hkN:k≤N) (i:Fin 4) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (hμ:∀j≤N,∀l,AEStronglyMeasurable (μ j l) volume):
    AEStronglyMeasurable (HierarchyVelocitySplitting.nonself q L N k i ε μ) volume:=by
  apply AEStronglyMeasurable.add
  · apply Finset.aestronglyMeasurable_fun_sum ((Finset.range (N+1)).erase k)
    intro j hj
    apply Finset.aestronglyMeasurable_fun_sum Finset.univ
    intro l _
    exact (aestronglyMeasurable_canonicalVelocity
      (hμ j (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)) l)).const_smul
        (Scales.Gamma q L j*ε l)
  · apply Finset.aestronglyMeasurable_fun_sum (Finset.univ.erase i)
    intro j _
    exact (aestronglyMeasurable_canonicalVelocity (hμ k hkN j)).const_smul (Scales.Gamma q L k*ε j)

end EulerLean.Patch.CanonicalHierarchyComponent
