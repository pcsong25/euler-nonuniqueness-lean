/-
Actual parameter continuity of the exterior patch mean, source PDF85-86.
The original field is only required continuous on its provided physical
region. The actual density vanishes outside the fixed radius-two ball.
Its genuine top/L1 memberships and the true compact-family local bound
give a weighted integrable majorant BEFORE dominated convergence.
The parameter may be a time-interval subtype; no global exterior extension,
assigned continuous mean, prescribed centroid, time derivative or ODE is used.
-/
import EulerLean.Patch.WienerExteriorGalerkinLipschitz
import EulerLean.Imported.LeanPDE.CompactParametricIntegral
import EulerLean.Patch.CenteredDensityEstimate

noncomputable section
namespace EulerLean.Patch.RadialExteriorTimeContinuity
open Set Filter MeasureTheory Metric Euler RadialExteriorOperator FourierRadialConstraints RadialSeriesMean
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)
open scoped Topology

theorem continuous_mean {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {V : X → Plane → Plane} {S : Set Plane}
    (hV : ContinuousOn (Function.uncurry V) (univ ×ˢ S))
    {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (hs : (∑' m,‖f m‖)<1)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    Continuous (fun t:X => mean η (V t) b f) := by
  let μ := RadialAreaCentroid.density (profile f)
  have hμ : Integrable μ volume := RadialAreaCentroid.integrable_density (continuous_profile f)
  have hTop : MemLp μ ⊤ volume := memLp_density (continuous_profile f) ⊤
  have hzero (y : Plane) (hy : y∉closedBall (0:Plane) 2) : μ y=0 := by
    have hn : 2<‖y‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hy
    have hd : y∉RadialDomain.domain (profile f) := by
      intro h
      exact (profile_lt_two hf hs (Complex.arg y)).not_gt (hn.trans h)
    exact indicator_of_notMem hd _
  have hpoint (y : Plane) (hy : y∈closedBall (0:Plane) 2) : b+η • y∈S := by
    have hn : ‖y‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hy
    apply hball
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
    nlinarith only [hn,hη,hηR]
  have hc : ContinuousOn (fun p:X×Plane => V p.1 (b+η • p.2)) (univ ×ˢ closedBall (0:Plane) 2) :=
    hV.comp (continuous_fst.prodMk (continuous_const.add (continuous_snd.const_smul η))).continuousOn
      (fun p hp => ⟨mem_univ _,hpoint p.2 hp.2⟩)
  have hi (t : X) : Integrable (fun y:Plane => μ y • (η • V t (b+η • y))) volume := by
    apply CenteredDensityEstimate.integrable_weighted hTop (Eventually.of_forall hzero)
    have hh : ContinuousOn (fun y:Plane => V t (b+η • y)) (closedBall (0:Plane) 2) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨mem_univ _,hy⟩)
    exact hh.const_smul η
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨U,hU,B,_hsub,hB⟩ := hc.exists_bound_nhds_of_isCompact isOpen_univ (isCompact_closedBall (0:Plane) 2) (mem_univ t)
  change ContinuousAt (fun s:X => ∫ y:Plane,μ y • (η • V s (b+η • y))) t
  apply continuousAt_of_dominated (bound := fun y:Plane => ‖μ y‖*(η*B))
  · exact Eventually.of_forall (fun s => (hi s).aestronglyMeasurable)
  · filter_upwards [hU] with s hsU
    exact Eventually.of_forall (fun y => by
      by_cases hy : y∈closedBall (0:Plane) 2
      · rw [norm_smul,norm_smul,Real.norm_of_nonneg hη.le]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB s hsU y hy) hη.le) (norm_nonneg _)
      · simp only [hzero y hy,zero_smul,norm_zero,zero_mul,le_refl])
  · exact hμ.norm.mul_const _
  · exact Eventually.of_forall (fun y => by
      by_cases hy : y∈closedBall (0:Plane) 2
      · have hh : Continuous (fun s:X => V s (b+η • y)) := hc.comp_continuous
          (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,hy⟩)
        exact (hh.const_smul η).continuousAt.const_smul (μ y)
      · simp only [hzero y hy,zero_smul]
        exact continuousAt_const)

theorem continuous_areaNormal_family {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {V : X → Plane → Plane} {S : Set Plane}
    (hV : ContinuousOn (Function.uncurry V) (univ ×ˢ S))
    {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (hs : (∑' m,‖f m‖)<1)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    Continuous (fun p:X×𝕋 => areaNormal η (V p.1) b f p.2) := by
  have hm := continuous_mean hV hf hs hball hη hηR
  have hc : Continuous (fun p:X×𝕋 => V p.1 (boundary η b f p.2)) := hV.comp_continuous
    (continuous_fst.prodMk ((continuous_boundary η b f).comp continuous_snd))
      (fun p => ⟨mem_univ _,boundary_mem hf hs hball hη hηR p.2⟩)
  have hw : Continuous (fun p:X×𝕋 => deRotated η (V p.1) b f p.2) :=
    ((fourier (-1)).continuous.comp continuous_snd).mul
      ((hc.const_smul η).sub (hm.comp continuous_fst))
  exact (((radius f).continuous.comp continuous_snd).mul (Complex.continuous_re.comp hw)).sub
    (((slope f).continuous.comp continuous_snd).mul (Complex.continuous_im.comp hw))

theorem continuous_fourier_coefficient {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {V : X → Plane → Plane} {S : Set Plane}
    (hV : ContinuousOn (Function.uncurry V) (univ ×ˢ S))
    {f : ℤ → ℂ} (hf : Summable (fun m => ‖f m‖)) (hs : (∑' m,‖f m‖)<1)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) (m : ℤ) :
    Continuous (fun t:X => fourierCoeff (fun θ:𝕋 => (areaNormal η (V t) b f θ:ℂ)) m) := by
  have hc := Complex.continuous_ofReal.comp (continuous_areaNormal_family hV hf hs hball hη hηR)
  exact PDE.continuous_integral_of_compact
    (((fourier (-m)).continuous.comp continuous_snd).smul hc)

theorem continuous_exteriorField {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {V : X → Plane → Plane} {S : Set Plane}
    (hV : ContinuousOn (Function.uncurry V) (univ ×ˢ S))
    {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : WeightedWienerSpace.Space ℤ) (hg : ‖g‖≤1/64)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    Continuous (fun t:X => WienerCoupledGalerkin.exteriorField hρ η (V t) N b g) := by
  have hf := WienerCoupledGalerkin.graph_data hρ N g hg
  have he (t : X) : WienerCoupledGalerkin.exteriorField hρ η (V t) N b g=
      ∑ m∈WienerFiniteHighBand.band N,
        (lp.singleContinuousLinearMap ℂ (fun _:ℤ => ℂ) 1 m)
          ((CircularMultiplier.weight ρ 1 m:ℂ)*fourierCoeff
            (fun θ:𝕋 => (areaNormal η (V t) b (WienerCoupledGalerkin.graph hρ N g) θ:ℂ)) m) := by
    conv_lhs => rw [← WienerCoupledGalerkin.projection_exteriorField hρ η (V t) N b g]
    rw [WienerFiniteHighBand.projection,WienerRadiusCompact.finiteProjection]
    simp only [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro m hm
    rw [WienerRadiusCompact.coordinate_apply]
    congr 1
    change (CircularMultiplier.weight ρ 1 m:ℂ)*
      WienerFiniteHighBand.truncate N (fourierCoeff (fun θ:𝕋 =>
        (areaNormal η (V t) b (WienerCoupledGalerkin.graph hρ N g) θ:ℂ))) m=_
    simp only [WienerFiniteHighBand.truncate,indicator_of_mem hm]
  simp_rw [he]
  apply continuous_finsetSum
  intro m _hm
  exact (lp.singleContinuousLinearMap ℂ (fun _:ℤ => ℂ) 1 m).continuous.comp
    ((continuous_fourier_coefficient hV hf.1 hf.2.2 hball hη hηR m).const_mul _)

theorem continuousOn_field_at_state {I J : Set ℝ} {V : ℝ → Plane → Plane} {S : Set Plane}
    (hV : ContinuousOn (Function.uncurry V) (I ×ˢ S))
    {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (a : WienerCoupledGalerkin.State N)
    (ha : ‖(a.2:WeightedWienerSpace.Space ℤ)‖≤1/64)
    {R η : ℝ} (hball : closedBall a.1 R⊆S) (hη : 0<η) (hηR : η≤R/4)
    (hclock : ∀ ζ∈J,η^2*ζ∈I) :
    ContinuousOn (fun ζ:ℝ => WienerCoupledGalerkin.field hρ η ε V N ζ a) J := by
  rw [continuousOn_iff_continuous_domRestrict]
  let W : J → Plane → Plane := fun ζ x => V (η^2*ζ) x
  have hW : ContinuousOn (Function.uncurry W) (univ ×ˢ S) :=
    hV.comp (((continuous_const.mul continuous_subtype_val).comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hclock p.1 p.1.property,hp.2⟩)
  have hf := WienerCoupledGalerkin.graph_data hρ N (a.2:WeightedWienerSpace.Space ℤ) ha
  have hm := continuous_mean hW hf.1 hf.2.2 hball hη hηR
  have he := continuous_exteriorField hW hρ N (a.2:WeightedWienerSpace.Space ℤ) ha hball hη hηR
  have hs : Continuous (fun ζ:J => WienerCoupledGalerkin.shapeField hρ η ε (W ζ) N a.1 a.2) :=
    continuous_const.add he
  exact (hm.const_smul η).prodMk (hs.subtype_mk (fun ζ =>
    WienerCoupledGalerkin.shape_mem_range hρ η ε (W ζ) N a.1 a.2))

end EulerLean.Patch.RadialExteriorTimeContinuity
