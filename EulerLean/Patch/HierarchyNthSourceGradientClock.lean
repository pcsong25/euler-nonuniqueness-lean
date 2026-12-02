import EulerLean.Patch.HierarchyNthSourceJetComparison

/-!
# The actual nth-source gradient comparison on its ORIGINAL source clock

Source PDF pp.47--48, the three nth-source coefficients following (5.13).
The actual transported four-tag comparison is derived internally at the
SAME original physical time before applying any scalar coefficient bound.
The full original Comparison output is retained.

P is the actual mean-aligned observation difference divided by R_k; Q is
the SUM of actual centered source-centroid differences divided by d_n;
V is BOTH actual four-variance sums divided by a_n^2. Genuine first/second
integrability and variance nonnegativity precede their use. Exact primary
subtraction identities give each relative displacement; no moving-frame
velocity, center identity, desired relative envelope or variance cap is
assumed. No time, phase, original age or source clock is changed.

The committed source(5.13) translation/variance estimates with csep=1/2,
and the genuine nth summand of the original other-index mass sum, give
256*tau_n*h^beta*P +16*positionRatio_n^3*Q +1408*eta_n^2*V. This is a bound
in actual observed quantities, not a relative forcing/bootstrap closure.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceGradientClock
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open Vortex.ConfigurationField
open scoped Topology ENNReal

def mean (μ:Fin 4→Plane→ℝ) : Plane := (4:ℝ)⁻¹ • ∑i:Fin 4,center (μ i)

def positionDifference (L:ℝ) (k:ℕ) (μ ν:Fin 4→Plane→ℝ) (x₁ x₂:Plane) : ℝ :=
  ‖(x₁-mean μ)-(x₂-mean ν)‖/Scales.R L k

def shapeDifference (q L:ℝ) (n:ℕ) (μ ν:Fin 4→Plane→ℝ) : ℝ :=
  (∑i:Fin 4,‖(center (μ i)-mean μ)-(center (ν i)-mean ν)‖)/Scales.d q L n

def varianceFactor (q L:ℝ) (n:ℕ) (μ ν:Fin 4→Plane→ℝ) : ℝ :=
  ((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i)))/(Scales.a q L n)^2

theorem displacement_sum (μ ν:Fin 4→Plane→ℝ) (x₁ x₂:Plane) :
    (∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)≤
      4*‖(x₁-mean μ)-(x₂-mean ν)‖+
        ∑i:Fin 4,‖(center (μ i)-mean μ)-(center (ν i)-mean ν)‖ := by
  calc
    _≤∑i:Fin 4,(‖(x₁-mean μ)-(x₂-mean ν)‖+
        ‖(center (μ i)-mean μ)-(center (ν i)-mean ν)‖) := by
      apply Finset.sum_le_sum
      intro i _
      have he : ((x₁-mean μ)-(x₂-mean ν))-
          ((center (μ i)-mean μ)-(center (ν i)-mean ν))=
            (x₁-center (μ i))-(x₂-center (ν i)) := by
        rw [sub_sub_sub_comm,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      rw [←he]
      exact norm_sub_le _ _
    _=_ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem at_time {T q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    {k n:ℕ} (hkn:k<n)
    {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω κ s)) (X κ) (Y κ))
    (μ:Fin 2→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→Fin 4→Plane→ℝ)
    (htr:∀κ i,Flow.ExactTransportOn T (μ κ i) (μ₀ κ i) (X κ))
    (h1:∀κ i,MemLp (μ₀ κ i) 1 volume) (hTop:∀κ i,MemLp (μ₀ κ i) ⊤ volume)
    (hpos:∀κ i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ κ i y)
    (hmass:∀κ i,(∫y:Plane,μ₀ κ i y)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z x:Fin 2→Plane)
    (hcarrier:∀κ i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z κ+(Scales.R L n:Plane)) (δ*Scales.R L n)→μ κ i t y=0)
    (hx:∀κ,x κ∈Metric.closedBall (Z κ+(Scales.R L k:Plane)) (2*δ*Scales.R L k)) :
    let ρ₁:=fun i=>μ 0 i t
    let ρ₂:=fun i=>μ 1 i t
    HierarchyNthSourceJetComparison.Comparison q L n k ρ₁ ρ₂ (x 0) (x 1) ∧
    Scales.tau q L n*‖fderiv ℝ (HierarchyVelocitySplitting.configuration q L strength (fun _ i=>ρ₁ i) n) (x 0)-
      fderiv ℝ (HierarchyVelocitySplitting.configuration q L strength (fun _ i=>ρ₂ i) n) (x 1)‖≤
      256*Scales.tau q L n*Scales.h L^Scales.beta q*positionDifference L k ρ₁ ρ₂ (x 0) (x 1)+
      16*Scales.positionRatio q L n^3*shapeDifference q L n ρ₁ ρ₂+
      1408*Scales.eta q L n^2*varianceFactor q L n ρ₁ ρ₂ := by
  dsimp only
  have hBase:=HierarchyNthSourceJetComparison.at_time (q:=q) hL hδ hδmax hkn hflow μ μ₀ htr h1 hTop hpos hmass
    t ht Z x hcarrier hx
  let ρ₁:=fun i:Fin 4=>μ 0 i t
  let ρ₂:=fun i:Fin 4=>μ 1 i t
  let R:=Scales.R L k
  let d:=Scales.d q L n
  let a:=Scales.a q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let P:=positionDifference L k ρ₁ ρ₂ (x 0) (x 1)
  let Q:=shapeDifference q L n ρ₁ ρ₂
  let V:=varianceFactor q L n ρ₁ ρ₂
  have hR:0<R:=Scales.R_pos L k
  have hd:0<d:=Scales.d_pos q L n
  have ha:0<a:=Scales.a_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hP:0≤P:=div_nonneg (norm_nonneg _) hR.le
  have hQ:0≤Q:=div_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg _)) hd.le
  have hVar (κ:Fin 2):0≤∑i:Fin 4,variance (μ κ i t) :=
    Finset.sum_nonneg (fun i _=>(hBase.1 κ i).2.2.2)
  have hV:0≤V:=div_nonneg (add_nonneg (hVar 0) (hVar 1)) (sq_nonneg _)
  have hRP : R*P=‖(x 0-mean ρ₁)-(x 1-mean ρ₂)‖ := by
    dsimp only [P,positionDifference,R]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Scales.R_pos L k).ne']
  have hdQ : d*Q=∑i:Fin 4,‖(center (ρ₁ i)-mean ρ₁)-(center (ρ₂ i)-mean ρ₂)‖ := by
    dsimp only [Q,shapeDifference,d]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Scales.d_pos q L n).ne']
  have haV : a^2*V=(∑i:Fin 4,variance (ρ₁ i))+(∑i:Fin 4,variance (ρ₂ i)) := by
    dsimp only [V,varianceFactor,a]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (Scales.a_pos q L n).ne')]
  have hDisp : (∑i:Fin 4,‖(x 0-center (ρ₁ i))-(x 1-center (ρ₂ i))‖)≤4*R*P+d*Q := by
    have hh:=displacement_sum ρ₁ ρ₂ (x 0) (x 1)
    rw [←hRP,←hdQ] at hh
    exact hh.trans_eq (by ring)
  have hRnk : Scales.R L n≤R := StoppedHierarchySeparation.radius_antitone
    (Scales.L_pos_of_log_eight_le hL).le hkn.le
  have hnMem : n∈(Finset.range (n+1)).erase k :=
    Finset.mem_erase.mpr ⟨hkn.ne.symm,Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  have hMassCoeff : Γ/R^2≤4*Scales.h L^Scales.beta q := by
    have hTerm:=Finset.single_le_sum
      (s:=(Finset.range (n+1)).erase k)
      (f:=fun j=>Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2)
      (fun j _=>div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _)) hnMem
    rw [max_eq_left hRnk] at hTerm
    exact hTerm.trans (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hScale hkn.le)
  have hTranslation : τ*Γ*d/(R/2)^3≤8*Scales.positionRatio q L n^3 := by
    have hh:=HierarchyRelativeCoefficientSums.nth_translation (q:=q) hL (by norm_num : (0:ℝ)<1/2) hkn
    convert! hh using 1 <;> ring
  have hVariance : τ*Γ*a^2/(R/2)^4≤16*Scales.eta q L n^2 := by
    have hh:=HierarchyRelativeCoefficientSums.nth_variance hq hL (by norm_num : (0:ℝ)<1/2) hkn
    convert! hh using 1 <;> ring
  have hPos : 64*(τ*Γ/R^2)*P≤256*τ*Scales.h L^Scales.beta q*P := by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMassCoeff hτ.le) hP
    calc
      _=64*(τ*(Γ/R^2)*P) := by ring
      _≤64*(τ*(4*Scales.h L^Scales.beta q)*P) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _=_ := by ring
  have hShape : 2*(τ*Γ*d/(R/2)^3)*Q≤16*Scales.positionRatio q L n^3*Q := by
    calc
      _=2*((τ*Γ*d/(R/2)^3)*Q) := by ring
      _≤2*((8*Scales.positionRatio q L n^3)*Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTranslation hQ) (by norm_num)
      _=_ := by ring
  have hVarianceTerm : 88*(τ*Γ*a^2/(R/2)^4)*V≤1408*Scales.eta q L n^2*V := by
    calc
      _=88*((τ*Γ*a^2/(R/2)^4)*V) := by ring
      _≤88*((16*Scales.eta q L n^2)*V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVariance hV) (by norm_num)
      _=_ := by ring
  refine ⟨hBase.2,?_⟩
  rcases hBase.2 with ⟨_,_,_,_,_,_,_,_,hGrad,_⟩
  rw [abs_of_pos hΓ] at hGrad
  apply (mul_le_mul_of_nonneg_left hGrad hτ.le).trans
  calc
    _≤τ*(Γ*((2/(R/2)^3)*(4*R*P+d*Q)+(88/(R/2)^4)*(a^2*V))) := by
      rw [haV]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hDisp (by positivity)) le_rfl) hΓ.le) hτ.le
    _=64*(τ*Γ/R^2)*P+2*(τ*Γ*d/(R/2)^3)*Q+88*(τ*Γ*a^2/(R/2)^4)*V := by
      field_simp [hR.ne']
      ring
    _≤256*τ*Scales.h L^Scales.beta q*P+16*Scales.positionRatio q L n^3*Q+
        1408*Scales.eta q L n^2*V := add_le_add (add_le_add hPos hShape) hVarianceTerm

end EulerLean.Patch.HierarchyNthSourceGradientClock
