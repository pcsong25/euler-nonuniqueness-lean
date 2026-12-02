import EulerLean.Patch.HierarchyExteriorFiniteGradient
import EulerLean.Euler.OffSourceKernelSecondDerivative

/-!
# Actual finite exterior Hessians and the adjacent-radius improvement

Source: PDF pages 30--31, the sharper Hessian estimate (4.2). Genuine
integrability of the reciprocal-cube coefficient row precedes the full
Frechet derivative of the ORIGINAL canonical velocity gradient. Actual
current hierarchy carriers give its bound 16/max(R_n,R_k)^3.

For the literal finite other-index field, the first derivative is identified
with the finite sum on an OPEN receiving neighborhood. Differentiating that
actual neighborhood identity proves the full second derivative; matching
pointwise jets alone would not suffice. The exact cubic mass-sum split and
Gaussian adjacent-radius estimate then give 256*h^beta*R_(n-1)^(nu-3) at
positive observed index n, uniformly in the finite cutoff.

These are actual spatial statements with explicit current L1, positivity,
unit mass and localization inputs. No smooth source, assigned Hessian,
space-time regularity, time derivative or full Lemma 4.2 is assumed. Small
generic operator-norm lemmas keep kernel checking within the default budget.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyExteriorHessian
open Set MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped ENNReal Topology

theorem canonical_hessian_bound {μ:Plane→ℝ} (hμ:Integrable μ volume)
    (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hsep:∀ᵐy ∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖):
    Integrable (fun y:Plane=>μ y • antiLinear (2*Complex.I/(star (x-y))^3)) volume ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity μ))
      (antiLinearMap.comp (∫y:Plane,μ y • antiLinear (2*Complex.I/(star (x-y))^3))) x ∧
    ‖fderiv ℝ (fderiv ℝ (canonicalVelocity μ)) x‖≤2/d^3 := by
  obtain ⟨hI,hD⟩:=OffSourceKernelSecondDerivative.hasFDerivAt_fderiv hμ aemeasurable_id hd hsep
  simp only [id_eq] at hI hD
  have hmajor:=hμ.mul_const (2/d^3)
  have hb:∀ᵐy ∂(volume:Measure Plane),
      ‖μ y • antiLinear (2*Complex.I/(star (x-y))^3)‖≤μ y*(2/d^3):=by
    filter_upwards [hpos,hsep] with y hypos hysep
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hypos,norm_antiLinear]
    by_cases hy:μ y=0
    · simp only [hy,zero_mul,le_refl]
    · apply mul_le_mul_of_nonneg_left _ hypos
      norm_num only [norm_div,norm_mul,Complex.norm_two,Complex.norm_I,norm_pow,norm_star,mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hd 3)
        (pow_le_pow_left₀ hd.le (hysep hy) 3)
  have hnorm:‖∫y:Plane,μ y • antiLinear (2*Complex.I/(star (x-y))^3)‖≤2/d^3:=by
    calc
      _ ≤ ∫y:Plane,‖μ y • antiLinear (2*Complex.I/(star (x-y))^3)‖:=norm_integral_le_integral_norm _
      _ ≤ ∫y:Plane,μ y*(2/d^3):=integral_mono_ae hI.norm hmajor hb
      _ = 2/d^3:=by rw [integral_mul_const,hmass,one_mul]
  refine ⟨hI,hD,?_⟩
  change ‖fderiv ℝ (fderiv ℝ (fun z:Plane=>∫y:Plane,μ y • kernel (z-y))) x‖≤2/d^3
  rw [hD.fderiv]
  calc
    _ ≤ ‖antiLinearMap‖*‖∫y:Plane,μ y • antiLinear (2*Complex.I/(star (x-y))^3)‖:=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*(2/d^3):=mul_le_mul norm_antiLinearMap_le_one hnorm (norm_nonneg _) zero_le_one
    _ = 2/d^3:=one_mul _

theorem source_hessian_bound {L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k:ℕ} (hnk:n≠k) (Z x:Plane) {μ:Plane→ℝ}
    (hμ:Integrable μ volume) (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y)
    (hmass:(∫y:Plane,μ y)=1)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hcarrier:∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ y=0):
    Integrable (fun y:Plane=>μ y • antiLinear (2*Complex.I/(star (x-y))^3)) volume ∧
    HasFDerivAt (fderiv ℝ (canonicalVelocity μ))
      (antiLinearMap.comp (∫y:Plane,μ y • antiLinear (2*Complex.I/(star (x-y))^3))) x ∧
    ‖fderiv ℝ (fderiv ℝ (canonicalVelocity μ)) x‖≤16/(max (Scales.R L n) (Scales.R L k))^3 := by
  have hsep:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnk Z x hx hcarrier
  have hell:0<max (Scales.R L n) (Scales.R L k):=
    (Scales.R_pos L n).trans_le (le_max_left _ _)
  have hh:=canonical_hessian_bound hμ hpos hmass (half_pos hell) hsep
  have he:2/(max (Scales.R L n) (Scales.R L k)/2)^3=
      16/(max (Scales.R L n) (Scales.R L k))^3:=by field_simp; ring
  simpa only [he] using hh

theorem other_index_mass_sum_eq {q L:ℝ} (hL:0≤L) {n N:ℕ} (hnN:n≤N) (p:ℕ):
    (∑k∈(Finset.range (N+1)).erase n,
      Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^p)=
      (∑k∈Finset.range n,Scales.Gamma q L k/Scales.R L k^p)+
      (∑k∈Finset.range (N-n),Scales.Gamma q L (n+1+k)/Scales.R L n^p):=by
  let f:ℕ→ℝ:=fun k=>Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k))^p
  have hanti:=StoppedHierarchySeparation.radius_antitone hL
  have hsplit:(∑k∈(Finset.range (N+1)).erase n,f k)=
      (∑k∈Finset.range n,f k)+(∑k∈Finset.range (N-n),f (n+1+k)):=by
    have hs:=Finset.sum_range_add f (n+1) (N-n)
    have he:=Finset.sum_erase_add (Finset.range (N+1)) f
      (show n∈Finset.range (N+1) by simpa only [Finset.mem_range] using Nat.lt_succ_of_le hnN)
    rw [show n+1+(N-n)=N+1 by omega] at hs
    rw [Finset.sum_range_succ f n] at hs
    linarith only [hs,he]
  have hout:(∑k∈Finset.range n,f k)=
      ∑k∈Finset.range n,Scales.Gamma q L k/Scales.R L k^p:=by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [f]
    rw [max_eq_right (hanti (Nat.le_of_lt (Finset.mem_range.mp hk)))]
  have hin:(∑k∈Finset.range (N-n),f (n+1+k))=
      ∑k∈Finset.range (N-n),Scales.Gamma q L (n+1+k)/Scales.R L n^p:=by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [f]
    rw [max_eq_left (hanti (show n≤n+1+k by omega))]
  change (∑k∈(Finset.range (N+1)).erase n,f k)=_
  rw [hsplit,hout,hin]

theorem other_index_sharp_hessian_mass_sum_le {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    {n N:ℕ} (hnN:n+1≤N):
    (∑k∈(Finset.range (N+1)).erase (n+1),
      Scales.Gamma q L k/(max (Scales.R L (n+1)) (Scales.R L k))^3)≤
      4*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
  rw [other_index_mass_sum_eq (Scales.L_pos_of_log_eight_le hL).le hnN]
  have hh:=Scales.ExteriorHierarchySums.sharp_hessian_mass_sum_le hq hL n (N-(n+1))
  simpa only [show n+1+1=n+2 by omega] using hh


theorem finite_field_second_derivative {q L δ:ℝ} (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n N:ℕ}
    (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hx:x∈Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)):
    (∀k∈(Finset.range (N+1)).erase n,∀j,
      Integrable (fun y:Plane=>μ k j y • antiLinear (2*Complex.I/(star (x-y))^3)) volume) ∧
    HasFDerivAt (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ))
      (∑k∈(Finset.range (N+1)).erase n,∑j:Fin 4,(Scales.Gamma q L k*ε j) •
        (antiLinearMap.comp (∫y:Plane,μ k j y • antiLinear (2*Complex.I/(star (x-y))^3)))) x:=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  have hkN (k:ℕ) (hk:k∈s):k≤N:=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hsource (k:ℕ) (hk:k∈s) (j:Fin 4):=
    source_hessian_bound hL hδ hδmax (Finset.mem_erase.mp hk).1.symm Z x
      (hμ k (hkN k hk) j) (hpos k (hkN k hk) j) (hmass k (hkN k hk) j)
      (Metric.ball_subset_closedBall hx) (hcarrier k (hkN k hk) j)
  have heField:HierarchyExteriorFiniteGradient.field q L N n ε μ=
      ∑k∈s,∑j:Fin 4,(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j):=by
    funext z
    simp only [HierarchyExteriorFiniteGradient.field,s,Finset.sum_apply,Pi.smul_apply]
  have hFirst (z:Plane)
      (hz:z∈Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)):
      HasFDerivAt (HierarchyExteriorFiniteGradient.field q L N n ε μ)
        (∑k∈s,∑j:Fin 4,(Scales.Gamma q L k*ε j) • fderiv ℝ (canonicalVelocity (μ k j)) z) z:=by
    have hF (k:ℕ) (hk:k∈s) (j:Fin 4):=
      HierarchyExteriorGradient.source_gradient_bound hL hδ hδmax
        (Finset.mem_erase.mp hk).1.symm Z z (hμ k (hkN k hk) j)
        (hpos k (hkN k hk) j) (hmass k (hkN k hk) j)
        (Metric.ball_subset_closedBall hz) (hcarrier k (hkN k hk) j)
    rw [heField]
    exact HasFDerivAt.sum (fun k hk=>HasFDerivAt.sum (fun j (_:j∈Finset.univ)=>
      (hF k hk j).2.2.1.differentiableAt.hasFDerivAt.const_smul (Scales.Gamma q L k*ε j)))
  have hDE:=HasFDerivAt.sum (fun k hk=>HasFDerivAt.sum (fun j (_:j∈Finset.univ)=>
    (hsource k hk j).2.1.const_smul (Scales.Gamma q L k*ε j)))
  have heGrad:fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N n ε μ)=ᶠ[𝓝 x]
      ∑k∈s,∑j:Fin 4,(Scales.Gamma q L k*ε j) • fderiv ℝ (canonicalVelocity (μ k j)):=by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    simpa only [Finset.sum_apply,Pi.smul_apply] using (hFirst z hz).fderiv
  have hDF:=hDE.congr_of_eventuallyEq heGrad
  exact ⟨fun k hk j=>(hsource k hk j).1,hDF⟩

theorem norm_smul_hessian_le (c:ℝ) (T:Plane→L[ℝ](Plane→L[ℝ]Plane)):
    ‖c • T‖≤‖c‖*‖T‖:=by
  exact ContinuousLinearMap.opNorm_smul_le c T
theorem norm_four_sum_le {E:Type*} [NormedAddCommGroup E] (s:Finset ℕ)
    (v:ℕ→Fin 4→E) (a:ℕ→ℝ) (hv:∀k∈s,∀j,‖v k j‖≤a k):
    ‖∑k∈s,∑j:Fin 4,v k j‖≤4*∑k∈s,a k:=by
  calc
    _ ≤ ∑k∈s,‖∑j:Fin 4,v k j‖:=norm_sum_le _ _
    _ ≤ ∑k∈s,∑j:Fin 4,‖v k j‖:=Finset.sum_le_sum (fun k _=>norm_sum_le _ _)
    _ ≤ ∑k∈s,∑j:Fin 4,a k:=by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.sum_le_sum (fun j _=>hv k hk j)
    _ = 4*∑k∈s,a k:=by
      norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [Finset.mul_sum]

theorem norm_signed_four_operator_sum_le (s:Finset ℕ) (Γ:ℕ→ℝ) (ε:Fin 4→ℝ)
    (T:ℕ→Fin 4→Plane→L[ℝ](Plane→L[ℝ]Plane)) (B:ℕ→ℝ)
    (hΓ:∀k∈s,0≤Γ k) (hε:∀j,|ε j|=1) (hT:∀k∈s,∀j,‖T k j‖≤B k):
    ‖∑k∈s,∑j:Fin 4,(Γ k*ε j) • T k j‖≤4*∑k∈s,Γ k*B k:=by
  apply norm_four_sum_le s (fun k j=>(Γ k*ε j) • T k j) (fun k=>Γ k*B k)
  intro k hk j
  have hc:‖Γ k*ε j‖=Γ k:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hΓ k hk),hε j,mul_one]
  apply (norm_smul_hessian_le (Γ k*ε j) (T k j)).trans
  rw [hc]
  exact mul_le_mul_of_nonneg_left (hT k hk j) (hΓ k hk)

theorem finite_field_hessian_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n+1≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀k≤N,∀j,Integrable (μ k j) volume)
    (hpos:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hx:x∈Metric.ball (Z+(Scales.R L (n+1):Plane)) (2*δ*Scales.R L (n+1))):
    (∀k∈(Finset.range (N+1)).erase (n+1),∀j,
      Integrable (fun y:Plane=>μ k j y • antiLinear (2*Complex.I/(star (x-y))^3)) volume) ∧
    HasFDerivAt (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N (n+1) ε μ))
      (∑k∈(Finset.range (N+1)).erase (n+1),∑j:Fin 4,(Scales.Gamma q L k*ε j) •
        (antiLinearMap.comp (∫y:Plane,μ k j y • antiLinear (2*Complex.I/(star (x-y))^3)))) x ∧
    ‖fderiv ℝ (fderiv ℝ (HierarchyExteriorFiniteGradient.field q L N (n+1) ε μ)) x‖≤
      256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase (n+1)
  have hkN (k:ℕ) (hk:k∈s):k≤N:=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hsource (k:ℕ) (hk:k∈s) (j:Fin 4):=
    source_hessian_bound hL hδ hδmax (Finset.mem_erase.mp hk).1.symm Z x
      (hμ k (hkN k hk) j) (hpos k (hkN k hk) j) (hmass k (hkN k hk) j)
      (Metric.ball_subset_closedBall hx) (hcarrier k (hkN k hk) j)
  obtain ⟨hRows,hDF⟩:=finite_field_second_derivative (n:=n+1) hL hδ hδmax ε μ Z x hμ hpos hmass hcarrier hx
  refine ⟨hRows,hDF,?_⟩
  rw [hDF.fderiv]
  let T:ℕ→Fin 4→Plane→L[ℝ](Plane→L[ℝ]Plane):=fun k j=>
    antiLinearMap.comp (∫y:Plane,μ k j y • antiLinear (2*Complex.I/(star (x-y))^3))
  have hT:∀k∈s,∀j,‖T k j‖≤16/(max (Scales.R L (n+1)) (Scales.R L k))^3:=by
    intro k hk j
    dsimp only [T]
    rw [←(hsource k hk j).2.1.fderiv]
    exact (hsource k hk j).2.2
  have hsum:=norm_signed_four_operator_sum_le s (Scales.Gamma q L) ε T
    (fun k=>16/(max (Scales.R L (n+1)) (Scales.R L k))^3)
    (fun k _=>(Scales.Gamma_pos q L k).le) hε hT
  apply hsum.trans
  calc
    _ = 64*∑k∈s,Scales.Gamma q L k/(max (Scales.R L (n+1)) (Scales.R L k))^3:=by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ 64*(4*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)):=
      mul_le_mul_of_nonneg_left (other_index_sharp_hessian_mass_sum_le hq hL hnN) (by norm_num)
    _ = 256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3):=by ring

end EulerLean.Patch.HierarchyExteriorHessian
