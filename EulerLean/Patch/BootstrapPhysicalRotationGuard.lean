import EulerLean.Patch.BootstrapPhysicalRotationIntegral
import EulerLean.Patch.BootstrapInitialActionSlope
import EulerLean.Patch.BootstrapStageNeighborhood

/-! The rotating-frame budget continues across a physical contact by absolute
continuity on a longer interval supplied directly by the canonical disks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPhysicalRotationGuard
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry
open HierarchySourceCurrentWeightedDefectC1 BootstrapStageNeighborhood
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q}

private theorem action_continuous (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ):
    ContinuousOn (action q L n (tags h mode)) (Icc (0:ℝ) 1):=by
  obtain ⟨F,hF,he,_⟩:=BootstrapInitialActionSlope.extension h h3 mode n
  exact hF.continuous.continuousOn.congr (fun t ht=>(he t ht).symm)

/-- A strict action margin and a positive physical separation on the old
interval give an integrable original defect strictly past its endpoint. -/
theorem extend_integrable {H g:ℝ} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    (hH:0≤H) (hH1:H<1) (hg:0<g)
    (ha:∀t∈Icc (0:ℝ) H,3/4≤action q L n (tags h mode) t)
    (hs:∀t∈Icc (0:ℝ) H,∀i j:Fin 4,j≠i → 2*g≤‖centers h mode n t i-centers h mode n t j‖):
    ∃U∈Ioc H (1:ℝ),IntervalIntegrable (rotationDefect h mode n) volume 0 (U/tau q L n):=by
  have ht:H∈Icc (0:ℝ) 1:=⟨hH,hH1.le⟩
  have hEnd:H∈Icc (0:ℝ) H:=⟨hH,le_rfl⟩
  have hA:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,(1/2:ℝ)<action q L n (tags h mode) t:=
    continuousWithinAt_const.eventually_lt ((action_continuous h h3 mode n) H ht)
      (lt_of_lt_of_le (by norm_num:(1/2:ℝ)<3/4) (ha H hEnd))
  have hSep:∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,∀i j:Fin 4,j≠i → g<‖centers h mode n t i-centers h mode n t j‖:=by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij:j=i
    · exact Eventually.of_forall (fun _ hne=>False.elim (hne hij))
    · have hc:=((center_continuous h h3 mode n i).sub (center_continuous h h3 mode n j)).norm
      exact (continuousWithinAt_const.eventually_lt (hc H ht)
        (lt_of_lt_of_le (by linarith:g<2*g) (hs H hEnd i j hij))).mono fun _ hh _=>hh
  obtain ⟨U,hU,hnear⟩:=right_interval hH hH1 (hA.and hSep)
  refine ⟨U,hU,BootstrapPhysicalRotationIntegral.integrable h h3 mode n (hH.trans_lt hU.1) hU.2 hg ?_ ?_⟩
  · intro t ht
    by_cases htH:t≤H
    · exact (by norm_num:(1/2:ℝ)≤3/4).trans (ha t ⟨ht.1,htH⟩)
    · exact (hnear t ⟨le_of_not_ge htH,ht.2⟩).1.le
  · intro t ht i j hij
    by_cases htH:t≤H
    · exact (by linarith:g≤2*g).trans (hs t ⟨ht.1,htH⟩ i j hij)
    · exact ((hnear t ⟨le_of_not_ge htH,ht.2⟩).2 i j hij).le

private theorem primitive {U:ℝ} (h:Pair q L N hq) (mode:Fin 2) (n:ℕ) (hU:0≤U)
    (hi:IntervalIntegrable (rotationDefect h mode n) volume 0 (U/tau q L n)):
    ContinuousOn (fun t=>∫s in 0..t/tau q L n,rotationDefect h mode n s) (Icc (0:ℝ) U):=by
  have hτ:=tau_pos q L n
  have p:ContinuousOn (fun x=>∫s in 0..x,rotationDefect h mode n s) (Icc (0:ℝ) (U/tau q L n)):=by
    simpa only [uIcc_of_le (div_nonneg hU hτ.le)] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  exact p.comp (continuous_id.div_const _).continuousOn
    (fun t ht=>⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩)

/-- This includes physical zero. The proof recovers integrability on the
larger prefix before applying continuity to the measured old price. -/
theorem on_right {H g C:ℝ} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    (hH:0≤H) (hH1:H<1) (hg:0<g) (hC:0<C)
    (ha:∀t∈Icc (0:ℝ) H,3/4≤action q L n (tags h mode) t)
    (hs:∀t∈Icc (0:ℝ) H,∀i j:Fin 4,j≠i → 2*g≤‖centers h mode n t i-centers h mode n t j‖)
    (hBudget:(∫s in 0..H/tau q L n,rotationDefect h mode n s)≤C):
    ∃U∈Ioc H (1:ℝ),∀t∈Icc H U,IntervalIntegrable (rotationDefect h mode n) volume 0 (t/tau q L n) ∧
      (∫s in 0..t/tau q L n,rotationDefect h mode n s)<2*C:=by
  obtain ⟨V,hV,hi⟩:=extend_integrable h h3 mode n hH hH1 hg ha hs
  have p:=primitive h mode n (hH.trans hV.1.le) hi
  have hn:= (p H ⟨hH,hV.1.le⟩).eventually_lt continuousWithinAt_const
    (hBudget.trans_lt (by linarith:C<2*C))
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp hn
  let U:=min V (H+ε/2)
  have hU:H<U:=lt_min hV.1 (lt_add_of_pos_right _ (half_pos hε))
  refine ⟨U,⟨hU,(min_le_left ..).trans hV.2⟩,?_⟩
  intro t ht
  have htV:t≤V:=ht.2.trans (min_le_left ..)
  have hτ:=tau_pos q L n
  refine ⟨hi.mono_set ?_,hball ⟨?_,⟨hH.trans ht.1,htV⟩⟩⟩
  · rw [uIcc_of_le (div_nonneg (hH.trans ht.1) hτ.le),uIcc_of_le (div_nonneg (hH.trans hV.1.le) hτ.le)]
    exact Icc_subset_Icc_right ((div_le_div_iff_of_pos_right hτ).mpr htV)
  · rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2.trans (min_le_right V (H+ε/2)),hε]

/-- First-contact form. Every premise about a time-dependent guard is
on the old half-open interval, including the improved rotation budget. -/
theorem from_left {H g C:ℝ} (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ)
    (hH:0<H) (hH1:H<1) (hg:0<g) (hC:0<C)
    (ha:∀t∈Ico (0:ℝ) H,3/4≤action q L n (tags h mode) t)
    (hs:∀t∈Ico (0:ℝ) H,∀i j:Fin 4,j≠i → 2*g≤‖centers h mode n t i-centers h mode n t j‖)
    (hBudget:∀t∈Ico (0:ℝ) H,(∫s in 0..t/tau q L n,rotationDefect h mode n s)≤C):
    ∃U∈Ioc H (1:ℝ),∀t∈Icc H U,IntervalIntegrable (rotationDefect h mode n) volume 0 (t/tau q L n) ∧
      (∫s in 0..t/tau q L n,rotationDefect h mode n s)<2*C:=by
  have hcl:H∈closure (Ico (0:ℝ) H):=by rw [closure_Ico hH.ne];exact ⟨hH.le,le_rfl⟩
  have sub:Ico (0:ℝ) H⊆Icc (0:ℝ) 1:=fun t ht=>⟨ht.1,ht.2.le.trans hH1.le⟩
  have ht:H∈Icc (0:ℝ) 1:=⟨hH.le,hH1.le⟩
  have hA:∀t∈Icc (0:ℝ) H,3/4≤action q L n (tags h mode) t:=by
    intro t ht'
    rcases ht'.2.lt_or_eq with hl|he
    · exact ha t ⟨ht'.1,hl⟩
    · subst t
      exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const (((action_continuous h h3 mode n) H ht).mono sub) ha
  have hSep:∀t∈Icc (0:ℝ) H,∀i j:Fin 4,j≠i → 2*g≤‖centers h mode n t i-centers h mode n t j‖:=by
    intro t ht' i j hij
    rcases ht'.2.lt_or_eq with hl|he
    · exact hs t ⟨ht'.1,hl⟩ i j hij
    · subst t
      have hc:=((center_continuous h h3 mode n i).sub (center_continuous h h3 mode n j)).norm
      exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const ((hc H ht).mono sub) (fun t ht=>hs t ht i j hij)
  obtain ⟨V,hV,hi⟩:=extend_integrable h h3 mode n hH.le hH1 hg hA hSep
  have p:=primitive h mode n (hH.le.trans hV.1.le) hi
  have hBudgetH:=ContinuousWithinAt.closure_le hcl ((p H ⟨hH.le,hV.1.le⟩).mono
    (show Ico (0:ℝ) H⊆Icc (0:ℝ) V from fun t ht=>⟨ht.1,ht.2.le.trans hV.1.le⟩)) continuousWithinAt_const hBudget
  exact on_right h h3 mode n hH.le hH1 hg hC hA hSep hBudgetH

end EulerLean.Patch.BootstrapPhysicalRotationGuard
