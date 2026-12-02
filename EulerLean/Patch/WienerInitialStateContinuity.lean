/-
Strong l1 continuity at the INITIAL full moving radius, source PDF86--87.
No positive analytic gap is assumed at that endpoint. PRIMARY finite-head
approximation and the exact l1 complement norm show that coefficient
convergence plus a genuine upper norm bound with vanishing excess imply
strong convergence. Summability constructs every moving weighted state
BEFORE its norm is used. The scalar excess can be B*t on closed right
time intervals; neither a higher-strip continuous path nor a derivative,
energy law or uniform existence claim is assumed.
-/
import EulerLean.Patch.WienerRadiusCompact

noncomputable section
namespace EulerLean.Patch.WienerInitialStateContinuity
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusCompact
open scoped Topology
local notation "E"=>Space ℤ

theorem norm_complement (s:Finset ℤ) (x:E):
    ‖x-finiteProjection s x‖=‖x‖-‖finiteProjection s x‖:=by
  have hTail:=lp.norm_compl_sum_single (by norm_num : 0<(1:ENNReal).toReal) x s
  have hHead:=lp.norm_sum_single (by norm_num : 0<(1:ENNReal).toReal) (fun m:ℤ=>x m) s
  simp only [ENNReal.toReal_one,Real.rpow_one] at hTail hHead
  simpa only [finiteProjection,_root_.sum_apply,coordinate_apply,hHead] using hTail

theorem tendsto_of_coordinates_of_norm_bound {α:Type*} {l:Filter α} {X:α→E} {x:E}
    (hcoord:∀m:ℤ,Tendsto (fun t=>X t m) l (𝓝 (x m))) {e:α→ℝ}
    (he:Tendsto e l (𝓝 0)) (hBound:∀ᶠt in l,‖X t‖≤‖x‖+e t):
    Tendsto X l (𝓝 x):=by
  classical
  have hApprox:Tendsto (fun s:Finset ℤ=>finiteProjection s x) atTop (𝓝 x):=by
    simpa only [HasSum,SummationFilter.unconditional_filter,finiteProjection,_root_.sum_apply,coordinate_apply] using
      (lp.hasSum_single (by norm_num : (1:ENNReal)≠⊤) x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs⟩:=((Metric.tendsto_nhds.mp hApprox) (ε/8) (by positivity)).exists
  have hTail:‖x-finiteProjection s x‖<ε/8:=by simpa only [dist_eq_norm,norm_sub_rev] using hs
  have hHead:Tendsto (fun t=>finiteProjection s (X t)) l (𝓝 (finiteProjection s x)):=by
    have hh:=tendsto_finsetSum s (fun m _=>
      (lp.singleContinuousLinearMap ℂ (fun _:ℤ=>ℂ) 1 m).continuous.tendsto _ |>.comp (hcoord m))
    simpa only [finiteProjection,_root_.sum_apply,coordinate_apply,
      lp.singleContinuousLinearMap_apply,Function.comp_def] using hh
  filter_upwards [hBound,(Metric.tendsto_nhds.mp hHead) (ε/8) (by positivity),
    (tendsto_order.mp he).2 (ε/4) (by positivity)] with t ht hh het
  have hSmall:‖finiteProjection s (X t)-finiteProjection s x‖<ε/8:=by
    simpa only [dist_eq_norm] using hh
  have hReverse:‖finiteProjection s x‖-‖finiteProjection s (X t)‖≤
      ‖finiteProjection s (X t)-finiteProjection s x‖:=by
    simpa only [norm_sub_rev] using norm_sub_norm_le (finiteProjection s x) (finiteProjection s (X t))
  have hTriangle:‖X t-x‖≤‖finiteProjection s (X t)-finiteProjection s x‖+
      ‖X t-finiteProjection s (X t)‖+‖x-finiteProjection s x‖:=by
    have hh:=norm_sub_le ((finiteProjection s (X t)-finiteProjection s x)+
      (X t-finiteProjection s (X t))) (x-finiteProjection s x)
    rw [show (finiteProjection s (X t)-finiteProjection s x)+(X t-finiteProjection s (X t))-
      (x-finiteProjection s x)=X t-x from by abel] at hh
    have hn:=norm_add_le (finiteProjection s (X t)-finiteProjection s x)
      (X t-finiteProjection s (X t))
    linarith only [hh,hn]
  rw [norm_complement] at hTriangle
  have hNorm:=norm_complement s x
  rw [dist_eq_norm]
  linarith only [hTriangle,hNorm,hReverse,hSmall,hTail,ht,het,hε]

theorem moving_state_tendsto {α:Type*} {l:Filter α} (k:ℕ) {r:α→ℝ} {r₀:ℝ}
    {f:α→ℤ→ℂ} {f₀:ℤ→ℂ}
    (hSum:∀t,Summable (fun m=>weight (r t) k m*‖f t m‖))
    (hSum₀:Summable (fun m=>weight r₀ k m*‖f₀ m‖))
    (hr:Tendsto r l (𝓝 r₀)) (hcoeff:∀m:ℤ,Tendsto (fun t=>f t m) l (𝓝 (f₀ m)))
    {e:α→ℝ} (he:Tendsto e l (𝓝 0))
    (hBound:∀ᶠt in l,wienerNorm (r t) k (f t)≤wienerNorm r₀ k f₀+e t):
    let G:=fun t=>ofCoefficients (weight_pos (r t) k) (f t) (hSum t)
    let G₀:=ofCoefficients (weight_pos r₀ k) f₀ hSum₀
    Tendsto G l (𝓝 G₀) ∧ Tendsto (fun t=>wienerNorm (r t) k (f t)) l (𝓝 (wienerNorm r₀ k f₀)):=by
  dsimp only
  let G:=fun t=>ofCoefficients (weight_pos (r t) k) (f t) (hSum t)
  let G₀:=ofCoefficients (weight_pos r₀ k) f₀ hSum₀
  have hNorm (t:α):‖G t‖=wienerNorm (r t) k (f t):=by
    rw [norm_eq_wienerNorm,coefficients_ofCoefficients]
  have hNorm₀:‖G₀‖=wienerNorm r₀ k f₀:=by
    rw [norm_eq_wienerNorm,coefficients_ofCoefficients]
  have hcoord (m:ℤ):Tendsto (fun t=>G t m) l (𝓝 (G₀ m)):=by
    have hw:Continuous (fun a:ℝ=>(weight a k m:ℂ)):=by unfold weight;fun_prop
    simpa only [G,G₀,ofCoefficients,Function.comp_def] using (hw.tendsto r₀ |>.comp hr).mul (hcoeff m)
  have hStrong:Tendsto G l (𝓝 G₀):=tendsto_of_coordinates_of_norm_bound hcoord he (by
    simpa only [hNorm,hNorm₀] using hBound)
  exact ⟨hStrong,by simpa only [hNorm,hNorm₀] using hStrong.norm⟩

end EulerLean.Patch.WienerInitialStateContinuity
