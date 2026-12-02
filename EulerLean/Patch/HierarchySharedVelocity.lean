/-
The shared other-index field at two actual configurations, PDF31.
The exact kernel difference retains BOTH endpoint pole distances. Its
mixed maximum-radius denominator is dominated by the gradient mass sum
at the smaller receiving radius. Thus this proof never integrates a
gradient along a segment crossing an intervening source configuration.
All four signed canonical fields and all remaining finite indices are
retained. Original kernel rows are integrable before the velocity bound.
No time regularity, prescribed crossing, current derivative or exterior
estimate is assumed. Every statement applies at the SAME current Z.
-/
import EulerLean.Patch.SeparatedCanonicalDifference
import EulerLean.Patch.HierarchyExteriorFiniteGradient

noncomputable section
namespace EulerLean.Patch.HierarchySharedVelocity
open Set MeasureTheory Euler
open scoped ENNReal

theorem ordered_mass_sum {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) {n k N:ℕ} (hnk:n≤k) (hkN:k≤N):
    (∑j∈((Finset.range (N+1)).erase n).erase k,
      Scales.Gamma q L j/(max (Scales.R L n) (Scales.R L j)*max (Scales.R L k) (Scales.R L j)))
      ≤4*Scales.h L^Scales.beta q:=by
  have hanti:=StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le
  have hs:((Finset.range (N+1)).erase n).erase k⊆(Finset.range (N+1)).erase k:=by
    intro j hj
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2⟩
  calc
    _≤∑j∈((Finset.range (N+1)).erase n).erase k,
        Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2:=by
      apply Finset.sum_le_sum
      intro j _
      have hp:0<max (Scales.R L k) (Scales.R L j):=
        (Scales.R_pos L k).trans_le (le_max_left _ _)
      apply div_le_div_of_nonneg_left (Scales.Gamma_pos q L j).le (sq_pos_of_pos hp)
      simpa only [pow_two] using mul_le_mul_of_nonneg_right
        (max_le_max (hanti hnk) le_rfl) hp.le
    _≤∑j∈(Finset.range (N+1)).erase k,
        Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2:=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun j _ _=>div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
    _≤4*Scales.h L^Scales.beta q:=
      HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hsep hkN

theorem mass_sum {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) {n k N:ℕ} (hnN:n≤N) (hkN:k≤N):
    (∑j∈((Finset.range (N+1)).erase n).erase k,
      Scales.Gamma q L j/(max (Scales.R L n) (Scales.R L j)*max (Scales.R L k) (Scales.R L j)))
      ≤4*Scales.h L^Scales.beta q:=by
  rcases le_total n k with hnk|hkn
  · exact ordered_mass_sum hq hL hsep hnk hkN
  · have hh:=ordered_mass_sum hq hL hsep hkn hnN
    simpa only [Finset.erase_right_comm,mul_comm] using hh

def field (q L:ℝ) (N n k:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):Plane:=
  ∑j∈((Finset.range (N+1)).erase n).erase k,∑i:Fin 4,
    (Scales.Gamma q L j*ε i) • canonicalVelocity (μ j i) x

theorem difference_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k N:ℕ} (hnN:n≤N) (hkN:k≤N) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (Z x x':Plane)
    (hμ:∀j≤N,∀i,Integrable (μ j i) volume)
    (hpos:∀j≤N,∀i,∀ᵐy ∂(volume:Measure Plane),0≤μ j i y)
    (hmass:∀j≤N,∀i,(∫y:Plane,μ j i y)=1)
    (hcarrier:∀j≤N,∀i,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx':x'∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k)):
    (∀j∈((Finset.range (N+1)).erase n).erase k,∀i,
      Integrable (fun y:Plane=>μ j i y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ j i y • kernel (x'-y)) volume) ∧
      ‖field q L N n k ε μ x-field q L N n k ε μ x'‖≤
        64*Scales.h L^Scales.beta q*‖x-x'‖:=by
  let s:=((Finset.range (N+1)).erase n).erase k
  have hsource (j:ℕ) (hj:j∈s) (i:Fin 4):=by
    have hmem:=Finset.mem_erase.mp hj
    have hinner:=Finset.mem_erase.mp hmem.2
    have hjN:j≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp hinner.2)
    exact SeparatedCanonicalDifference.source_bound hL hδ hδmax hinner.1.symm hmem.1.symm Z x x'
      (hμ j hjN i) (hpos j hjN i) (hmass j hjN i) hx hx' (hcarrier j hjN i)
  have hterm (j:ℕ) (hj:j∈s) (i:Fin 4):
      ‖(Scales.Gamma q L j*ε i) • (canonicalVelocity (μ j i) x-canonicalVelocity (μ j i) x')‖≤
        Scales.Gamma q L j*(4*‖x-x'‖/
          (max (Scales.R L n) (Scales.R L j)*max (Scales.R L k) (Scales.R L j))):=by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε i,mul_one]
    exact mul_le_mul_of_nonneg_left (hsource j hj i).2.2 (Scales.Gamma_pos q L j).le
  refine ⟨fun j hj i=>⟨(hsource j hj i).1,(hsource j hj i).2.1⟩,?_⟩
  have heq:field q L N n k ε μ x-field q L N n k ε μ x'=
      ∑j∈s,∑i:Fin 4,(Scales.Gamma q L j*ε i) •
        (canonicalVelocity (μ j i) x-canonicalVelocity (μ j i) x'):=by
    simp only [field,s,smul_sub,Finset.sum_sub_distrib]
  rw [heq]
  calc
    _≤∑j∈s,‖∑i:Fin 4,(Scales.Gamma q L j*ε i) •
        (canonicalVelocity (μ j i) x-canonicalVelocity (μ j i) x')‖:=norm_sum_le _ _
    _≤∑j∈s,∑i:Fin 4,‖(Scales.Gamma q L j*ε i) •
        (canonicalVelocity (μ j i) x-canonicalVelocity (μ j i) x')‖:=
      Finset.sum_le_sum (fun j _=>norm_sum_le _ _)
    _≤∑j∈s,∑i:Fin 4,Scales.Gamma q L j*(4*‖x-x'‖/
        (max (Scales.R L n) (Scales.R L j)*max (Scales.R L k) (Scales.R L j))):=by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum (fun i _=>hterm j hj i)
    _=16*‖x-x'‖*∑j∈s,Scales.Gamma q L j/
        (max (Scales.R L n) (Scales.R L j)*max (Scales.R L k) (Scales.R L j)):=by
      norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _≤16*‖x-x'‖*(4*Scales.h L^Scales.beta q):=
      mul_le_mul_of_nonneg_left (mass_sum hq hL hsep hnN hkN) (by positivity)
    _=64*Scales.h L^Scales.beta q*‖x-x'‖:=by ring

end EulerLean.Patch.HierarchySharedVelocity
