import EulerLean.Patch.HierarchyExteriorFiniteGradient
import EulerLean.Patch.HierarchyVelocitySplitting
import EulerLean.Vortex.ConfigurationField

/-!
# Actual absolute nth-source gradient on the original observing clock

Source printed47--48, (5.12)--(5.13). The four original probability densities
and their actual macro carriers give genuine kernel integrability and a
spatial derivative before its norm is estimated. The original tau_n is kept;
no graph at n, phase lift, variance cap or relative forcing law is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceAbsoluteGradientC1
open Set MeasureTheory Euler Vortex.ConfigurationField KernelGradient
open scoped ENNReal

theorem at_point {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {k n:ℕ} (hkn:k<n) (μ:Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀i,Integrable (μ i) volume)
    (hpos:∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hmass:∀i,(∫y:Plane,μ i y)=1)
    (hcarrier:∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n)→μ i y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k)):
    let U:=HierarchyVelocitySplitting.configuration q L strength (fun _ i=>μ i) n
    (∀i,Integrable (fun y:Plane=>μ i y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ i y • gradient (x-y)) volume) ∧
    HasFDerivAt U (∑i:Fin 4,(Scales.Gamma q L n*strength i) •
      (∫y:Plane,μ i y • gradient (x-y))) x ∧
    Scales.tau q L n*‖fderiv ℝ U x‖≤64*(Scales.tau q L n*Scales.h L^Scales.beta q):=by
  dsimp only
  have hsource (i:Fin 4):=HierarchyExteriorGradient.source_gradient_bound hL hδ hδmax
    hkn.ne Z x (hμ i) (hpos i) (hmass i) hx (hcarrier i)
  have hRnk:Scales.R L n≤Scales.R L k:=StoppedHierarchySeparation.radius_antitone
    (Scales.L_pos_of_log_eight_le hL).le hkn.le
  have hD:=HasFDerivAt.sum (fun i (_:i∈Finset.univ)=>
    (hsource i).2.2.1.const_smul (Scales.Gamma q L n*strength i))
  have hDF:HasFDerivAt (HierarchyVelocitySplitting.configuration q L strength (fun _ i=>μ i) n)
      (∑i:Fin 4,(Scales.Gamma q L n*strength i) •
        (∫y:Plane,μ i y • gradient (x-y))) x:=by
    convert! hD using 1
  have hMass:Scales.Gamma q L n/(Scales.R L k)^2≤4*Scales.h L^Scales.beta q:=by
    have hnMem:n∈(Finset.range (n+1)).erase k:=
      Finset.mem_erase.mpr ⟨hkn.ne.symm,Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
    have ht:=Finset.single_le_sum
      (s:=(Finset.range (n+1)).erase k)
      (f:=fun j=>Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2)
      (fun j _=>div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _)) hnMem
    rw [max_eq_left hRnk] at ht
    exact ht.trans (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hScale hkn.le)
  have hTerm (i:Fin 4):‖(Scales.Gamma q L n*strength i) •
      (∫y:Plane,μ i y • gradient (x-y))‖≤4*(Scales.Gamma q L n/(Scales.R L k)^2):=by
    have hs:|strength i|=1:=by fin_cases i <;> norm_num [strength]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L n),hs,mul_one]
    have hb:=(hsource i).2.2.2
    rw [max_eq_left hRnk] at hb
    rw [←(hsource i).2.2.1.fderiv]
    exact (mul_le_mul_of_nonneg_left hb (Scales.Gamma_pos q L n).le).trans_eq (by ring)
  have hAbs:‖fderiv ℝ (HierarchyVelocitySplitting.configuration q L strength (fun _ i=>μ i) n) x‖≤
      64*Scales.h L^Scales.beta q:=by
    rw [hDF.fderiv]
    calc
      _≤∑i:Fin 4,‖(Scales.Gamma q L n*strength i) •
        (∫y:Plane,μ i y • gradient (x-y))‖:=norm_sum_le _ _
      _≤∑_i:Fin 4,4*(Scales.Gamma q L n/(Scales.R L k)^2):=
        Finset.sum_le_sum (fun i _=>hTerm i)
      _=16*(Scales.Gamma q L n/(Scales.R L k)^2):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
      _≤16*(4*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left hMass (by norm_num)
      _=64*Scales.h L^Scales.beta q:=by ring
  refine ⟨fun i=>⟨(hsource i).1,(hsource i).2.1⟩,hDF,?_⟩
  exact (mul_le_mul_of_nonneg_left hAbs (Scales.tau_pos q L n).le).trans_eq (by ring)

end EulerLean.Patch.HierarchyNthSourceAbsoluteGradientC1
