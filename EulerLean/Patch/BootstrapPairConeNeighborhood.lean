import EulerLean.Patch.BootstrapStageNeighborhood
import EulerLean.Patch.BootstrapOutgoingEntryMargins

/-! The surplus at the actual outgoing section keeps both dipoles and
the signed midpoint in the stronger cone on a physical neighborhood.
All observations use the same measured rotation and original centroids. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPairConeNeighborhood
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry
open BootstrapStageNeighborhood
open scoped Topology

def Bounds {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (h:Pair q L N hq) (n:ℕ)
    (e:Circle) (tout t:ℝ):Prop:=
  let b:=centers h 1 n
  let y:=GeneralPairs.q (b t)
  let len:=C.Kout*d q L n+Gamma q L n/d q L n*(t-tout)
  2*C.c₀*len< inner ℝ y (e:Plane) ∧ ‖y‖<(C.C₀/2)*len ∧
    |inner ℝ y (perp (e:Plane))|<(C.ε₀/2)*inner ℝ y (e:Plane) ∧
    ‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b tout)‖<(C.ε₀/2)*d q L n ∧
    ‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b tout)‖<(C.ε₀/2)*d q L n

theorem near_entry {q L tout:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (C:Constants) (hC:C.positive) (e:Circle) (ht:tout∈Icc (0:ℝ) 1)
    (margin:let y:=GeneralPairs.q (centers h 1 n tout)
      3*C.c₀*C.Kout*d q L n≤ inner ℝ y (e:Plane) ∧ ‖y‖≤3*C.C₀*C.Kout*d q L n/8 ∧
      |inner ℝ y (perp (e:Plane))|≤(3*C.ε₀/8)*inner ℝ y (e:Plane)):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] tout,Bounds C h n e tout t:=by
  let b:=centers h 1 n
  let y:=fun t=>GeneralPairs.q (b t)
  let len:=fun t=>C.Kout*d q L n+Gamma q L n/d q L n*(t-tout)
  obtain ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,_,_,_,hc₀,hC₀,hε⟩:=hC
  have hd:=d_pos q L n
  have hlen:len tout=C.Kout*d q L n:=by simp [len]
  obtain ⟨hpos,hnorm,hperp⟩:=margin
  have hg:0< inner ℝ (y tout) (e:Plane):=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by norm_num) hc₀) hK) hd) hpos
  have hp:2*C.c₀*len tout< inner ℝ (y tout) (e:Plane):=by
    rw [hlen]
    nlinarith only [hpos,mul_pos (mul_pos hc₀ hK) hd]
  have hnorm':‖y tout‖<(C.C₀/2)*len tout:=by
    rw [hlen]
    nlinarith only [hnorm,mul_pos (mul_pos hC₀ hK) hd]
  have hperp':|inner ℝ (y tout) (perp (e:Plane))|<(C.ε₀/2)*inner ℝ (y tout) (e:Plane):=by
    exact hperp.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hε]) hg)
  have hc:=center_continuous h h3 1 n
  have hy:ContinuousOn y (Icc (0:ℝ) 1):=
    (((hc 0).add (hc 2)).div_const (2:Plane)).sub (((hc 1).add (hc 3)).div_const (2:Plane))
  have hlenC:Continuous len:=by dsimp only [len];fun_prop
  have hpr:ContinuousOn (fun t=>inner ℝ (y t) (e:Plane)) (Icc (0:ℝ) 1):=hy.inner continuousOn_const
  have htr:ContinuousOn (fun t=>|inner ℝ (y t) (perp (e:Plane))|) (Icc (0:ℝ) 1):=(hy.inner continuousOn_const).abs
  have hd₁:ContinuousOn (fun t=>‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b tout)‖) (Icc (0:ℝ) 1):=
    (((hc 0).sub (hc 2)).sub continuousOn_const).norm
  have hd₂:ContinuousOn (fun t=>‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b tout)‖) (Icc (0:ℝ) 1):=
    (((hc 1).sub (hc 3)).sub continuousOn_const).norm
  have heps:0<(C.ε₀/2)*d q L n:=mul_pos (half_pos hε) hd
  have h₁:=((hlenC.const_mul (2*C.c₀)).continuousWithinAt).eventually_lt (hpr tout ht) hp
  have h₂:=(hy.norm tout ht).eventually_lt (hlenC.const_mul (C.C₀/2)).continuousWithinAt hnorm'
  have h₃:=(htr tout ht).eventually_lt ((hpr.const_mul (C.ε₀/2)) tout ht) hperp'
  have h₄:=(hd₁ tout ht).eventually_lt continuousWithinAt_const (by simpa using heps)
  have h₅:=(hd₂ tout ht).eventually_lt continuousWithinAt_const (by simpa using heps)
  exact h₁.and (h₂.and (h₃.and (h₄.and h₅)))

end EulerLean.Patch.BootstrapPairConeNeighborhood
