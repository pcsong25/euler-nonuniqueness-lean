import EulerLean.Patch.HierarchyExteriorGradient
import EulerLean.Scales.ExteriorHierarchySums

/-!
# Actual finite other-index gradient bound

Source: PDF pages 30--31, the spatial-gradient part of (4.1). The field is
the LITERAL finite sum of the four signed transported patch canonical
fields at every other index. A kernel-proved split at the observed index
identifies the max-radius mass sum with the coarser and finer Gaussian
sums. Thus the scalar bound is uniform in the finite cutoff.

The current carriers supply genuine active-source clearance before BOTH
kernel rows are proved integrable and the original canonical convolutions
are differentiated. Only afterward are the actual derivatives summed and
their operator norms estimated. The resulting constant 64 is independent
of the cutoff, observed index and scale L under the stated margins.

This is a current-slice estimate from actual integrability, nonnegativity,
unit mass and stopped localization. It assumes no exterior derivative or
exterior norm. It does not construct the finite Euler families, establish
the rest of Definition 4.1, or infer joint space-time C-infinity regularity.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyExteriorFiniteGradient
open Set MeasureTheory Euler KernelGradient
open scoped ENNReal

theorem other_index_mass_sum_le {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) {n N:ℕ} (hnN:n≤N):
    (∑k∈(Finset.range (N+1)).erase n,
      Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^2)≤4*Scales.h L^Scales.beta q:=by
  let f:ℕ→ℝ:=fun k=>Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^2
  have hanti:=StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le
  have hsplit:(∑k∈(Finset.range (N+1)).erase n,f k)=
      (∑k∈Finset.range n,f k)+(∑k∈Finset.range (N-n),f (n+1+k)):=by
    have hs:=Finset.sum_range_add f (n+1) (N-n)
    have he:=Finset.sum_erase_add (Finset.range (N+1)) f
      (show n∈Finset.range (N+1) by simpa only [Finset.mem_range] using Nat.lt_succ_of_le hnN)
    rw [show n+1+(N-n)=N+1 by omega] at hs
    rw [Finset.sum_range_succ f n] at hs
    linarith only [hs,he]
  have hout:(∑k∈Finset.range n,f k)=
      ∑k∈Finset.range n,Scales.Gamma q L k/Scales.R L k^2:=by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [f]
    rw [max_eq_right (hanti (Nat.le_of_lt (Finset.mem_range.mp hk)))]
  have hin:(∑k∈Finset.range (N-n),f (n+1+k))=
      ∑k∈Finset.range (N-n),Scales.Gamma q L (n+1+k)/Scales.R L n^2:=by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [f]
    rw [max_eq_left (hanti (show n≤n+1+k by omega))]
  change (∑k∈(Finset.range (N+1)).erase n,f k)≤_
  rw [hsplit,hout,hin]
  exact Scales.ExteriorHierarchySums.gradient_mass_sum_le hq hL hsep n (N-n)

def field (q L:ℝ) (N n:ℕ) (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):Plane:=
  ∑k∈(Finset.range (N+1)).erase n,∑j:Fin 4,
    (Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) x

theorem gradient_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)):
    (∀k∈(Finset.range (N+1)).erase n,∀j,
      Integrable (fun y:Plane=>μ k j y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ k j y • gradient (x-y)) volume) ∧
    HasFDerivAt (field q L N n ε μ)
      (∑k∈(Finset.range (N+1)).erase n,∑j:Fin 4,
        (Scales.Gamma q L k*ε j) • (∫y:Plane,μ k j y • gradient (x-y))) x ∧
    ‖fderiv ℝ (field q L N n ε μ) x‖≤64*Scales.h L^Scales.beta q:=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  have hsource (k:ℕ) (hk:k∈s) (j:Fin 4):=
    HierarchyExteriorGradient.source_gradient_bound hL hδ hδmax
      (Finset.mem_erase.mp hk).1.symm Z x
      (hμ k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) j)
      (hpos k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) j)
      (hmass k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) j)
      hx (hcarrier k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) j)
  have hD:=HasFDerivAt.sum (fun k hk=>HasFDerivAt.sum (fun j (_:j∈Finset.univ)=>
    (hsource k hk j).2.2.1.const_smul (Scales.Gamma q L k*ε j)))
  have hDF:HasFDerivAt (field q L N n ε μ)
      (∑k∈s,∑j:Fin 4,(Scales.Gamma q L k*ε j) • (∫y:Plane,μ k j y • gradient (x-y))) x:=by
    have heField:field q L N n ε μ=
        ∑k∈s,∑j:Fin 4,(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j):=by
      funext z
      simp only [field,s,Finset.sum_apply,Pi.smul_apply]
    rw [heField]
    exact hD
  refine ⟨fun k hk j=>⟨(hsource k hk j).1,(hsource k hk j).2.1⟩,hDF,?_⟩
  rw [hDF.fderiv]
  have hterm (k:ℕ) (hk:k∈s) (j:Fin 4):
      ‖(Scales.Gamma q L k*ε j) • (∫y:Plane,μ k j y • gradient (x-y))‖≤
        Scales.Gamma q L k*(4/(max (Scales.R L n) (Scales.R L k))^2):=by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L k),hε j,mul_one]
    apply mul_le_mul_of_nonneg_left _ (Scales.Gamma_pos q L k).le
    rw [←(hsource k hk j).2.2.1.fderiv]
    exact (hsource k hk j).2.2.2
  calc
    _ ≤ ∑k∈s,‖∑j:Fin 4,(Scales.Gamma q L k*ε j) • (∫y:Plane,μ k j y • gradient (x-y))‖:=
      norm_sum_le _ _
    _ ≤ ∑k∈s,∑j:Fin 4,‖(Scales.Gamma q L k*ε j) • (∫y:Plane,μ k j y • gradient (x-y))‖:=
      Finset.sum_le_sum (fun k _=>norm_sum_le _ _)
    _ ≤ ∑k∈s,∑j:Fin 4,Scales.Gamma q L k*(4/(max (Scales.R L n) (Scales.R L k))^2):=by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.sum_le_sum (fun j _=>hterm k hk j)
    _ = 16*∑k∈s,Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^2:=by
      norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ 16*(4*Scales.h L^Scales.beta q):=
      mul_le_mul_of_nonneg_left (other_index_mass_sum_le hq hL hsep hnN) (by norm_num)
    _ = 64*Scales.h L^Scales.beta q:=by ring

end EulerLean.Patch.HierarchyExteriorFiniteGradient
