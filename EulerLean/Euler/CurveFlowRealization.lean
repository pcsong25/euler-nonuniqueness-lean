import EulerLean.Euler.MeasurePreservingBoundedLimit

/-!
# Honest real-time realization of the constructed continuous trajectories

One genuine strongly measurable C([0,T],Plane)-valued label map is evaluated at
the actual continuous projection onto [0,T]. This gives a truly jointly
measurable real-time map. On the physical interval it is the SAME curve.
Common-label Lipschitz control and the true initial value derive global
bounded displacement and actual absolute continuity on the entire interval.
No endpoint differentiability of this clipped realization is asserted.

The measure-preservation theorem applies the genuine bounded-displacement
limit proof to actual approximate RLFs and the common-label uniform limit,
then evaluates at projected times. No limit MP or inverse identity is supplied
as a hypothesis. The actual trajectory ODE still requires passing the drift
composition and integral equation; this module does not assume or claim it.
-/

noncomputable section
namespace EulerLean.Euler.CurveFlowRealization
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

def map {T:ℝ} (hT:0≤T) (Z:Plane→C(Icc (0:ℝ) T,Plane)) (t:ℝ) (x:Plane) : Plane :=
  Z x (projIcc 0 T hT t)

theorem map_eq {T:ℝ} (hT:0≤T) (Z:Plane→C(Icc (0:ℝ) T,Plane)) {t:ℝ} (ht:t∈Icc 0 T) (x:Plane) :
    map hT Z t x=Z x ⟨t,ht⟩ := by
  simp only [map,projIcc_of_mem hT ht]

theorem measurable {T:ℝ} (hT:0≤T) {Z:Plane→C(Icc (0:ℝ) T,Plane)} (hZm:StronglyMeasurable Z) :
    Measurable (Function.uncurry (map hT Z)) := by
  let : MeasurableSpace C(Icc (0:ℝ) T,Plane) := borel _
  let : BorelSpace C(Icc (0:ℝ) T,Plane) := ⟨rfl⟩
  have hm:Measurable (fun p:ℝ×Plane↦(Z p.2,projIcc 0 T hT p.1)) :=
    (hZm.measurable.comp measurable_snd).prodMk ((continuous_projIcc (h:=hT)).measurable.comp measurable_fst)
  have he:Continuous (fun p:C(Icc (0:ℝ) T,Plane)×Icc (0:ℝ) T↦p.1 p.2) := continuous_eval
  exact he.measurable.comp hm

theorem displacement {T U:ℝ} (hT:0≤T) (hU:0≤U) {Z:Plane→C(Icc (0:ℝ) T,Plane)}
    (hZ:∀ᵐ x ∂volume,LipschitzWith U.toNNReal (Z x) ∧ Z x ⟨0,⟨le_rfl,hT⟩⟩=x) :
    ∀ᵐ x ∂volume,∀t:ℝ,‖map hT Z t x-x‖≤U*T := by
  filter_upwards [hZ] with x hx t
  let s:Icc (0:ℝ) T:=projIcc 0 T hT t
  have hd:=hx.1.dist_le_mul s ⟨0,⟨le_rfl,hT⟩⟩
  have hs:dist s (⟨0,⟨le_rfl,hT⟩⟩:Icc (0:ℝ) T)≤T := by
    change dist (s:ℝ) 0≤T
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg s.property.1] using s.property.2
  rw [hx.2,Real.coe_toNNReal _ hU,dist_eq_norm] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hs hU)

theorem trajectories {T U:ℝ} (hT:0≤T) {Z:Plane→C(Icc (0:ℝ) T,Plane)}
    (hZ:∀ᵐ x ∂volume,LipschitzWith U.toNNReal (Z x) ∧ Z x ⟨0,⟨le_rfl,hT⟩⟩=x) :
    ∀ᵐ x ∂volume,AbsolutelyContinuousOnInterval (fun t↦map hT Z t x) 0 T ∧ map hT Z 0 x=x := by
  filter_upwards [hZ] with x hx
  have hLip:LipschitzOnWith U.toNNReal (fun t↦map hT Z t x) (uIcc 0 T) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    have hs':s∈Icc 0 T := by simpa only [uIcc_of_le hT] using hs
    have ht':t∈Icc 0 T := by simpa only [uIcc_of_le hT] using ht
    rw [map_eq hT Z hs',map_eq hT Z ht']
    exact hx.1.dist_le_mul ⟨s,hs'⟩ ⟨t,ht'⟩
  exact ⟨hLip.absolutelyContinuousOnInterval,(map_eq hT Z ⟨le_rfl,hT⟩ x).trans hx.2⟩

theorem measurePreserving {T U:ℝ} (hT:0≤T) (hU:0≤U)
    {un Xn Yn:ℕ→ℝ→Plane→Plane}
    (hfn:∀n,Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    (hspeed:∀n,∀ᵐ z ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod volume),‖un n z.1 z.2‖≤U)
    {Z:Plane→C(Icc (0:ℝ) T,Plane)} (hZm:StronglyMeasurable Z) {φ:ℕ→ℕ}
    (hconv:∀ᵐ x ∂volume,∀ε>0,∀ᶠ n in atTop,∀t:Icc (0:ℝ) T,‖Xn (φ n) t x-Z x t‖<ε) :
    ∀t:ℝ,MeasurePreserving (map hT Z t) volume volume := by
  intro t
  exact MeasurePreservingBoundedLimit.flow_slices hT hU hfn hspeed hZm hconv (projIcc 0 T hT t)

end EulerLean.Euler.CurveFlowRealization
