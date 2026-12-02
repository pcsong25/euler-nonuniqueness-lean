/-
Actual local energy comparisons glue to ALL closed subintervals once the
SAME scalar energy is continuous and both costs are genuinely integrable.
Primary primitive continuity and integral additivity precede the use of
LocalEnergyPatching. No endpoint derivative, global AC or global energy
inequality is assumed. A PDE application must prove its local right-hand
comparisons on overlapping charts, source PDF86--87.
-/
import EulerLean.Foundation.EndpointIntegratedEnergy
import EulerLean.Foundation.LocalEnergyPatching

noncomputable section
namespace EulerLean.Foundation.LocalIntegratedEnergy
open Set MeasureTheory

theorem global_of_local {Q D F:ℝ→ℝ} {T c:ℝ} (hT:0≤T)
    (hQ:ContinuousOn Q (Icc 0 T)) (hD:IntervalIntegrable D volume 0 T)
    (hF:IntervalIntegrable F volume 0 T)
    (hLocal:∀t∈Ico (0:ℝ) T,∃δ>0,∀s∈Icc t (min T (t+δ)),
      Q s+c*(∫u in t..s,D u)≤Q t+∫u in t..s,F u):
    ∀a∈Icc (0:ℝ) T,∀b∈Icc a T,Q b+c*(∫t in a..b,D t)≤Q a+∫t in a..b,F t:=by
  let R:ℝ→ℝ:=fun t=>Q t+c*(∫s in (0:ℝ)..t,D s)-(∫s in (0:ℝ)..t,F s)
  have hDC:ContinuousOn (fun t=>∫s in (0:ℝ)..t,D s) (Icc 0 T):=by
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval' hD left_mem_uIcc
  have hFC:ContinuousOn (fun t=>∫s in (0:ℝ)..t,F s) (Icc 0 T):=by
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval' hF left_mem_uIcc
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
    have hDs:(∫t in a..b,D t)=(∫t in (0:ℝ)..b,D t)-(∫t in (0:ℝ)..a,D t):=by linarith only [hDadd]
    have hFs:(∫t in a..b,F t)=(∫t in (0:ℝ)..b,F t)-(∫t in (0:ℝ)..a,F t):=by linarith only [hFadd]
    rw [hDs,hFs]
    dsimp only [R]
    constructor <;> intro h <;> linarith only [h]
  have hAnti:AntitoneOn R (Icc 0 T):=LocalEnergyPatching.antitoneOn_of_local_right hRC (by
    intro t ht
    obtain ⟨δ,hδ,hd⟩:=hLocal t ht
    exact ⟨δ,hδ,fun s hs=>(hEq t ⟨ht.1,ht.2.le⟩ s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩).mp (hd s hs)⟩)
  intro a ha b hb
  exact (hEq a ha b hb).mpr (hAnti ha ⟨ha.1.trans hb.1,hb.2⟩ hb.1)

end EulerLean.Foundation.LocalIntegratedEnergy
