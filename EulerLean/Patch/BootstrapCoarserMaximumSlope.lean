import EulerLean.Patch.ActualCoarsePreliminaryMaximum
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The physical right slope of the manuscript's finite coarser maximum.
The three component estimates can be measured on their own natural clocks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserMaximumSlope
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1 ActualCoarsePreliminaryMaximum
open scoped Topology
open private ActualCoarsePreliminaryMaximum.maximum_eq ActualCoarsePreliminaryMaximum.observed_to_physical
  from EulerLean.Patch.ActualCoarsePreliminaryMaximum

theorem at_time {q L κ Λ t B:ℝ} {n:ℕ} (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (hB:0≤B)
    (hc:∀j:Fin n,
      let y:=fun u=>HierarchyAlignedPositions.alignedCenterDifference L (fun b k i=>center (μ b k i u)) n j
      HasDerivAt y (deriv y t) t ∧ tau q L n*‖deriv y t‖≤B)
    (hp:∀j:Fin n,let f:=fun z=>‖actualParameters q L (μ 1) j (Φ j.castSucc 1) z-
      actualParameters q L (μ 0) j (Φ j.castSucc 0) z‖
      ∀ε>0,∀ᶠ v:ℝ in 𝓝[>] 0,(f (time t (tau q L n) v)-f t)/v≤B+ε)
    (hg:∀(j:Fin n)(i:Fin 4),∀ε>0,∀ᶠ v:ℝ in 𝓝[>] 0,
      tau q L n*(ActualCoarseGraphPayment.graph q L κ Λ G j i (t+v)-
        ActualCoarseGraphPayment.graph q L κ Λ G j i t)/v≤B+ε) :
    let E:=coordinateMaximum q L κ Λ μ n Φ G
    ∀ε>0,∀ᶠ v:ℝ in 𝓝[>] 0,(E (t+v)-E t)/v≤B/tau q L n+ε := by
  have hτ:=tau_pos q L n
  have hRows (k:Label n) (ε:ℝ) (hε:0<ε):
      ∀ᶠ v:ℝ in 𝓝[>] 0,(component q L κ Λ μ n Φ G k (t+v)-component q L κ Λ μ n Φ G k t)/v≤B/tau q L n+ε := by
    obtain ⟨j,side⟩:=k
    rcases side with u|side
    · let y:=fun z=>HierarchyAlignedPositions.alignedCenterDifference L (fun b k i=>center (μ b k i z)) n j
      have hnorm:‖deriv y t‖≤B/tau q L n:=(le_div_iff₀ hτ).mpr (by simpa only [mul_comm] using (hc j).2)
      have hAt:HasDerivAt y (deriv y t) (t+id (0:ℝ)):=by simpa only [id_eq,add_zero] using (hc j).1
      have hShift:HasDerivAt (fun v=>y (t+v)) (deriv y t) 0:=by
        simpa only [Function.comp_def,id_eq,add_zero,one_smul] using hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add t)
      have hh:=hShift.hasDerivWithinAt.limsup_slope_norm_le (s:=Ioi (0:ℝ)) (hnorm.trans_lt (lt_add_of_pos_right _ hε))
      filter_upwards [hh,self_mem_nhdsWithin] with v hv hv0
      change 0<v at hv0
      apply le_of_lt
      rw [div_eq_mul_inv,mul_comm]
      simpa only [component,Sum.elim_inl,y,sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hv0] using hv
    · rcases side with u|i
      · let f:=fun z=>component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inl u)) z
        have ho:∀e>0,∀ᶠv:ℝ in 𝓝[>] 0,(f (time t (tau q L n) (0+v))-f (time t (tau q L n) 0))/v≤B+e:=by
          simpa only [f,component,Sum.elim_inr,Sum.elim_inl,time,zero_add,mul_zero,add_zero] using hp j
        simpa only [time,mul_zero,add_zero] using ActualCoarsePreliminaryMaximum.observed_to_physical hτ ho ε hε
      · filter_upwards [hg j i (tau q L n*ε) (mul_pos hτ hε)] with v hv
        have hle:(component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) (t+v)-
            component q L κ Λ μ n Φ G (j,Sum.inr (Sum.inr i)) t)/v≤(B+tau q L n*ε)/tau q L n:=
          (le_div_iff₀ hτ).mpr (by simpa only [component,Sum.elim_inr,mul_div_assoc,mul_comm _ (tau q L n)] using hv)
        exact hle.trans_eq (by field_simp)
  simpa only [ActualCoarsePreliminaryMaximum.maximum_eq] using
    FinitePositiveMaximumDini.common_bound (fun k:Label n=>component q L κ Λ μ n Φ G k) t
      (B/tau q L n) (div_nonneg hB hτ.le) hRows

end EulerLean.Patch.BootstrapCoarserMaximumSlope
