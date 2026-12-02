import Mathlib.MeasureTheory.Function.L2Space

/-!
# A genuine weak L2 limit retains the same measurable carrier

Source PDF65, support in the weak-vorticity passage. The actual L2 test is
THE LIMIT multiplied by the indicator of the carrier complement. Genuine
L2 membership precedes its pairing; every original pairing vanishes. Weak
convergence then forces the complement's squared norm to zero, proving
actual almost-everywhere support of the original limiting class. No pointwise
convergence, strong convergence, support certificate or limit identity is
assumed. This generic support lemma does not recover time-uniform Lq bounds.
-/

noncomputable section
namespace EulerLean.WeakL2Support
open Set Filter MeasureTheory
open scoped Topology

theorem ae_zero_outside {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} {s : Set α} (hs : MeasurableSet s)
    (hweak : ∀ g : Lp ℝ 2 μ,
      Tendsto (fun n => inner ℝ (f n) g) atTop (𝓝 (inner ℝ w g)))
    (hf : ∀ n, ∀ᵐ x ∂μ, x∉s → f n x=0) :
    ∀ᵐ x ∂μ, x∉s → w x=0 := by
  let g : Lp ℝ 2 μ := ((Lp.memLp w).indicator hs.compl).toLp (sᶜ.indicator (w:α → ℝ))
  have hg : (g:α → ℝ)=ᵐ[μ] sᶜ.indicator (w:α → ℝ) := MemLp.coeFn_toLp _
  have hn (n : ℕ) : inner ℝ (f n) g=0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hf n,hg] with x hx hgx
    rw [hgx]
    by_cases hxs : x∈s
    · simp only [indicator_of_notMem (notMem_compl_iff.mpr hxs),inner_zero_right,Pi.zero_apply]
    · simp only [hx hxs,inner_zero_left,Pi.zero_apply]
  have hz : inner ℝ w g=0 := tendsto_nhds_unique (hweak g)
    (by simpa only [hn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
  have he : inner ℝ w g=inner ℝ g g := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases hxs : x∈s
    · have hgx : g x=0 := by simpa only [indicator_of_notMem (notMem_compl_iff.mpr hxs)] using hx
      simp only [hgx,inner_zero_right]
    · have hgx : g x=w x := by simpa only [indicator_of_mem (mem_compl hxs)] using hx
      rw [hgx]
  have hg0 : g=0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (he ▸ hz)
  have hzero : (g:α → ℝ)=ᵐ[μ] 0 := hg0 ▸ Lp.coeFn_zero ℝ 2 μ
  filter_upwards [hg,hzero] with x hx hz hxs
  rw [indicator_of_mem (mem_compl hxs)] at hx
  exact hx.symm.trans hz

end EulerLean.WeakL2Support
