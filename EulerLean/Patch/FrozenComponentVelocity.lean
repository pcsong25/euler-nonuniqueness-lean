import EulerLean.Patch.SeparatedCanonicalSpeed
import EulerLean.Patch.HierarchyExteriorFiniteGradient

/-!
# The physical frozen velocity retains the companion patch fields

Source: PDF page 30, the definition preceding Lemma 4.2. For a selected
cluster P and observed component i, only the OTHER members of P are
replaced by point vortices. Every component outside P retains its actual
transported canonical patch field. The all-other-index field is added at
the SAME current observed center. The definition permits both the whole
four-component cluster and the two neutral-pair choices without changing
the physical circulation, clock or labels.

Actual point and active-source gaps give the internal nonself speed bound
8*Gamma/d. Kernel rows are proved integrable before the patch bound. This
does not establish the stage geometry that supplies those gaps, a
material derivative, or the full exterior estimate.
-/

noncomputable section
namespace EulerLean.Patch.FrozenComponentVelocity
open Set MeasureTheory Euler

def internal (Γ:ℝ) (ε:Fin 4→ℝ) (μ:Fin 4→Plane→ℝ) (b:Fin 4→Plane)
    (P:Finset (Fin 4)) (i:Fin 4):Plane:=
  (∑j∈P.erase i,(Γ*ε j) • kernel (b i-b j))+
    ∑j∈Finset.univ\P,(Γ*ε j) • canonicalVelocity (μ j) (b i)

def physical (q L:ℝ) (N n:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i:Fin 4):Plane:=
  internal (Scales.Gamma q L n) ε (μ n) b P i+
    HierarchyExteriorFiniteGradient.field q L N n ε μ (b i)

theorem internal_bound {Γ d:ℝ} (hΓ:0≤Γ) (hd:0<d) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:Fin 4→Plane→ℝ) (b:Fin 4→Plane) (P:Finset (Fin 4)) (i:Fin 4)
    (hpoint:∀j∈P.erase i,d≤‖b i-b j‖)
    (hμ:∀j∈Finset.univ\P,Integrable (μ j) volume)
    (hpos:∀j∈Finset.univ\P,∀ᵐy ∂(volume:Measure Plane),0≤μ j y)
    (hmass:∀j∈Finset.univ\P,(∫y:Plane,μ j y)=1)
    (hgap:∀j∈Finset.univ\P,∀ᵐy ∂(volume:Measure Plane),μ j y≠0→d≤‖b i-y‖):
    (∀j∈Finset.univ\P,Integrable (fun y:Plane=>μ j y • kernel (b i-y)) volume) ∧
      ‖internal Γ ε μ b P i‖≤8*Γ/d:=by
  have hpatch:=SeparatedCanonicalSpeed.four_component_bound (Finset.univ\P) ε hε μ hΓ hd (b i)
    hμ hpos hmass hgap
  have hc:(P.erase i).card≤4:=by
    simpa using Finset.card_le_card (Finset.subset_univ (P.erase i))
  have hpointbound:‖∑j∈P.erase i,(Γ*ε j) • kernel (b i-b j)‖≤4*Γ/d:=by
    calc
      _≤∑j∈P.erase i,‖(Γ*ε j) • kernel (b i-b j)‖:=norm_sum_le _ _
      _≤∑_j∈P.erase i,Γ*d⁻¹:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hΓ,hε j,mul_one,norm_kernel]
        exact mul_le_mul_of_nonneg_left
          ((inv_le_inv₀ (hd.trans_le (hpoint j hj)) hd).mpr (hpoint j hj)) hΓ
      _=((P.erase i).card:ℝ)*(Γ*d⁻¹):=by simp only [Finset.sum_const,nsmul_eq_mul]
      _≤4*(Γ*d⁻¹):=mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (mul_nonneg hΓ (inv_nonneg.mpr hd.le))
      _=4*Γ/d:=by rw [div_eq_mul_inv];ring
  refine ⟨hpatch.1,?_⟩
  exact (norm_add_le _ _).trans ((add_le_add hpointbound hpatch.2).trans_eq (by ring))

end EulerLean.Patch.FrozenComponentVelocity
