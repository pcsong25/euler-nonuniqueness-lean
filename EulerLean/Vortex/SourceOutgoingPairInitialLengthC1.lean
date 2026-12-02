import EulerLean.Vortex.SourceArcCenteredReference
import EulerLean.Vortex.ExitMap

/-!
# Finer outgoing annuli around the actual initial pair lengths

PDF15,41--42. The SAME retained isolated orbit has an actual cubic vector
rate. The existing scalar FTC/power-tail helper integrates it on a finite
interval, giving256/K² for BOTH fixed rotated reference pairs. A separate
endpoint triangle transfers this to the actual initial lengths. No orbit,
phase, time origin, patch ODE or initial matching is selected or assigned.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingPairInitialLengthC1
open Set Filter MeasureTheory ConfigurationField GeneralPairs

theorem reference_pair_drift {u:ℝ→VortexState} {a K:ℝ} (ha:a<0) (hK:16≤K)
    (hu:∀s∈Ioi a,HasDerivAt u (isolatedField (u s)) s)
    (hfree:∀s∈Ioi a,u s∈Vortex.collisionFree)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hR:Intrinsic.R (u 0).1 (u 0).2=8*K^2) (qrot:Circle):
    ∀t∈Ici (0:ℝ),
      let z:=SourceArcCenteredReference.reference qrot u
      ‖d₁ (z t)-d₁ (z 0)‖≤256/K^2 ∧ ‖d₂ (z t)-d₂ (z 0)‖≤256/K^2 :=by
  intro t ht
  dsimp only
  have hK0:0<K:=(by norm_num:(0:ℝ)<16).trans_le hK
  have hActual (s:ℝ) (hs:s∈Icc (0:ℝ) t):s∈Ioi a:=ha.trans_le hs.1
  have hD (s:ℝ) (hs:s∈Icc (0:ℝ) t):
      HasDerivAt (fun v=>OutgoingAsymptotics.vector u v-OutgoingAsymptotics.vector u 0)
        (OutgoingAsymptotics.vectorVelocity u s) s:=
    (OutgoingAsymptotics.hasDerivAt_vector (hu s (hActual s hs))).sub_const _
  have hVC:= (OutgoingAsymptotics.continuousOn_velocities
    (fun s hs=>hu s (hActual s hs)) (fun s hs=>hfree s (hActual s hs))).1
  have hRate (s:ℝ) (hs:s∈Icc (0:ℝ) t):
      ‖OutgoingAsymptotics.vectorVelocity u s‖≤0+512/(K+s)^3:=by
    simpa only [zero_add] using
      (OutgoingAsymptotics.time_estimates ha hK hu hfree hA hV hU hC hR s hs.1).2.2.2.2.2.2.1
  have hJ:(∫s in Ioi (0:ℝ),1/(K+s)^3)=1/(2*K^2):=by
    simpa only [add_zero] using OutgoingAsymptotics.integral_decay_three
      (K:=K) (s:=0) (by simpa only [add_zero] using hK0)
  have hFinite:=ExitMap.norm_bound_from_decay hK0 (by norm_num:(0:ℝ)≤512)
    (by norm_num:1<(3:ℕ)) hD hVC hRate hJ t ⟨ht,le_rfl⟩
  have hNumeric:512*(1/(2*K^2))=256/K^2:=by
    rw [mul_one_div,←div_div]
    norm_num
  have hVector:‖OutgoingAsymptotics.vector u t-OutgoingAsymptotics.vector u 0‖≤256/K^2:=by
    simpa only [sub_self,norm_zero,zero_add,zero_mul,add_zero,hNumeric] using hFinite
  have hPairs (s:ℝ) (hs:0≤s):
      d₁ (SourceArcCenteredReference.reference qrot u s)=
        rotation qrot (OutgoingAsymptotics.vector u s) ∧
      d₂ (SourceArcCenteredReference.reference qrot u s)=
        rotation qrot (-OutgoingAsymptotics.vector u s):=by
    have hp:=proposition22_central_pairs (hu s (ha.trans_le hs)) (hfree s (ha.trans_le hs))
    constructor
    · change rotation qrot _-rotation qrot _=_
      rw [←map_sub]
      exact congrArg (rotation qrot) hp.2.2.1
    · change rotation qrot _-rotation qrot _=_
      rw [←map_sub]
      exact congrArg (rotation qrot) hp.2.2.2.1
  constructor
  · rw [(hPairs t ht).1,(hPairs 0 le_rfl).1,←map_sub,LinearIsometryEquiv.norm_map]
    exact hVector
  · rw [(hPairs t ht).2,(hPairs 0 le_rfl).2,←map_sub,LinearIsometryEquiv.norm_map,
      neg_sub_neg,norm_sub_rev]
    exact hVector

theorem actual_length_drift (y₀ y z₀ z:Configuration) {ε E δ:ℝ}
    (hReference:‖d₁ z-d₁ z₀‖≤δ ∧ ‖d₂ z-d₂ z₀‖≤δ)
    (hCurrent:‖d₁ y-d₁ z‖+‖d₂ y-d₂ z‖≤ε)
    (hInitial:‖d₁ y₀-d₁ z₀‖+‖d₂ y₀-d₂ z₀‖≤E):
    |‖d₁ y‖-‖d₁ y₀‖|≤ε+E+δ ∧ |‖d₂ y‖-‖d₂ y₀‖|≤ε+E+δ :=by
  have hNorm (p₀ p w₀ w:Plane) (hRef:‖w-w₀‖≤δ)
      (hNow:‖p-w‖≤ε) (hStart:‖p₀-w₀‖≤E):|‖p‖-‖p₀‖|≤ε+E+δ:=by
    have hFirst:=norm_add_le (p-w) (w-p₀)
    have hSecond:=norm_add_le (w-w₀) (w₀-p₀)
    rw [sub_add_sub_cancel] at hFirst hSecond
    calc
      _≤‖p-p₀‖:=abs_norm_sub_norm_le p p₀
      _≤‖p-w‖+‖w-p₀‖:=hFirst
      _≤‖p-w‖+(‖w-w₀‖+‖w₀-p₀‖):=add_le_add le_rfl hSecond
      _≤ε+(δ+E):=add_le_add hNow (add_le_add hRef (by simpa only [norm_sub_rev] using hStart))
      _=ε+E+δ:=by ring
  exact ⟨hNorm _ _ _ _ hReference.1
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hCurrent)
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hInitial),
    hNorm _ _ _ _ hReference.2
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hCurrent)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hInitial)⟩

end EulerLean.Vortex.SourceOutgoingPairInitialLengthC1
