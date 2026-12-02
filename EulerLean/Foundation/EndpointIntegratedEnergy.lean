import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Genuine endpoint passage for an integrated energy inequality

This generic calculus leaf assumes actual continuous Q on [0,T] and true
interval integrability of the dissipation and forcing. An integrated
inequality proved on EVERY compact interior interval then holds on EVERY
ordered closed subinterval, including either endpoint. No absolute
continuity or assigned/endpoint derivative of Q is needed.

Actual integral primitives are continuous by primary Lebesgue calculus.
Integral additivity rewrites the energy inequality as an inequality for
one continuous scalar primitive. A SINGLE inward convex interpolation
approaches both selected endpoints while preserving their order and
remaining in the true interior. Passing these actual scalar limits gives
the endpoint inequality. T=0 is handled directly by zero interval integrals.
The integrability and interior energy law remain honest analytic inputs;
the source application must discharge them from its actual material path.
No PDE, uniform lifetime or completed source3.4 statement is asserted.
-/

noncomputable section
namespace EulerLean.EndpointIntegratedEnergy
open Set Filter MeasureTheory
open scoped Topology

theorem extend {Q D F:ℝ→ℝ} {T c:ℝ} (hT:0≤T)
    (hQ:ContinuousOn Q (Icc 0 T)) (hD:IntervalIntegrable D volume 0 T)
    (hF:IntervalIntegrable F volume 0 T)
    (hInterior:∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→
      Q b+c*(∫t in a..b,D t)≤Q a+∫t in a..b,F t):
    ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,
      Q b+c*(∫t in a..b,D t)≤Q a+∫t in a..b,F t := by
  by_cases hzero:T=0
  · subst T
    intro a ha b hb
    have ha0:a=0:=le_antisymm ha.2 ha.1
    have hb0:b=0:=by linarith only [hb.1,hb.2,ha0]
    subst a
    subst b
    simp
  have hTp:0<T:=lt_of_le_of_ne hT (Ne.symm hzero)
  let R:ℝ→ℝ:=fun t=>Q t+c*(∫s in (0:ℝ)..t,D s)-(∫s in (0:ℝ)..t,F s)
  have hDC:ContinuousOn (fun t=>∫s in (0:ℝ)..t,D s) (Icc 0 T):=by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hD left_mem_uIcc
  have hFC:ContinuousOn (fun t=>∫s in (0:ℝ)..t,F s) (Icc 0 T):=by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hF left_mem_uIcc
  have hRC:ContinuousOn R (Icc 0 T):=(hQ.add (hDC.const_mul c)).sub hFC
  have hSub {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤T):uIcc a b⊆uIcc (0:ℝ) T:=by
    rw [uIcc_of_le hab,uIcc_of_le hT]
    exact Icc_subset_Icc ha hb
  have hEq (a:ℝ) (ha:a∈Icc (0:ℝ) T) (b:ℝ) (hb:b∈Icc a T):
      (Q b+c*(∫t in a..b,D t)≤Q a+∫t in a..b,F t)↔R b≤R a:=by
    have hDadd:=intervalIntegral.integral_add_adjacent_intervals
      (hD.mono_set (hSub le_rfl ha.1 ha.2)) (hD.mono_set (hSub ha.1 hb.1 hb.2))
    have hFadd:=intervalIntegral.integral_add_adjacent_intervals
      (hF.mono_set (hSub le_rfl ha.1 ha.2)) (hF.mono_set (hSub ha.1 hb.1 hb.2))
    have hDs:(∫t in a..b,D t)=(∫t in (0:ℝ)..b,D t)-(∫t in (0:ℝ)..a,D t):=by
      linarith only [hDadd]
    have hFs:(∫t in a..b,F t)=(∫t in (0:ℝ)..b,F t)-(∫t in (0:ℝ)..a,F t):=by
      linarith only [hFadd]
    rw [hDs,hFs]
    dsimp only [R]
    constructor <;> intro h <;> linarith only [h]
  let ε:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have hε:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hεPos (n:ℕ):0<ε n:=by dsimp only [ε]; positivity
  have hεLe (n:ℕ):ε n≤1:=by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr
    have hn:0≤(n:ℝ):=Nat.cast_nonneg n
    linarith
  let seq (s:ℝ) (n:ℕ):ℝ:=(1-ε n)*s+ε n*(T/2)
  have hMem (s:ℝ) (hs:s∈Icc (0:ℝ) T) (n:ℕ):seq s n∈Ioo (0:ℝ) T:=by
    have hOne:=mul_nonneg (sub_nonneg.mpr (hεLe n)) hs.1
    have hTwo:=mul_nonneg (sub_nonneg.mpr (hεLe n)) (sub_nonneg.mpr hs.2)
    have hMid:=mul_pos (hεPos n) hTp
    dsimp only [seq]
    constructor <;> nlinarith only [hOne,hTwo,hMid]
  have hLimit (s:ℝ):Tendsto (seq s) atTop (𝓝 s):=by
    have hOne:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
    have hh:=((hOne.sub hε).mul_const s).add (hε.mul_const (T/2))
    simpa only [seq,sub_zero,one_mul,zero_mul,add_zero] using hh
  intro a ha b hb
  have hb0:b∈Icc (0:ℝ) T:=⟨ha.1.trans hb.1,hb.2⟩
  have hRA:Tendsto (fun n=>R (seq a n)) atTop (𝓝 (R a)):=
    (hRC a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hLimit a,Eventually.of_forall (fun n=>Ioo_subset_Icc_self (hMem a ha n))⟩)
  have hRB:Tendsto (fun n=>R (seq b n)) atTop (𝓝 (R b)):=
    (hRC b hb0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hLimit b,Eventually.of_forall (fun n=>Ioo_subset_Icc_self (hMem b hb0 n))⟩)
  apply (hEq a ha b hb).mpr
  apply le_of_tendsto_of_tendsto hRB hRA
  apply Eventually.of_forall
  intro n
  have habn:seq a n≤seq b n:=by
    dsimp only [seq]
    exact add_le_add (mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.mpr (hεLe n))) le_rfl
  exact (hEq _ (Ioo_subset_Icc_self (hMem a ha n)) _
    ⟨habn,(hMem b hb0 n).2.le⟩).mp (hInterior _ (hMem a ha n) _ (hMem b hb0 n) habn)

end EulerLean.EndpointIntegratedEnergy
