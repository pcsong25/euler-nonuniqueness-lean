/-
One small core scale chosen BEFORE every finite Fourier cutoff and every
small initial graph, source PDF86--87 restart guards. Positivity and the
literal geometric/analytic thresholds are discharged by an explicit
positive minimum. No trajectory, current graph bound, crossing or uniform
lifespan is assumed. The deliberately conservative linear minimum uses
eta<=1 to control eta squared; it changes no stated target estimate.
-/
import EulerLean.Patch.MaterialUniformBootstrapParameters

noncomputable section
namespace EulerLean.Patch.MaterialSmallScaleParameters
open Set

theorem choose {R Kloc J:ℝ} (hR:0<R) (hKloc:0<Kloc) (hJK:8*J≤Kloc):
    ∃ηstar>0,∀η∈Ioc (0:ℝ) ηstar,
      η≤R/16 ∧ η≤1 ∧ 0<Kloc*η^2 ∧
      Kloc*η^2≤min (R/32) (1/1024:ℝ) ∧ J*η^2≤(Kloc*η^2)/8:=by
  let ηstar:ℝ:=min (R/16) (min 1 (min ((R/32)/(Kloc+1)) ((1/1024:ℝ)/(Kloc+1))))
  have hstar:0<ηstar:=lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  refine ⟨ηstar,hstar,?_⟩
  intro η hη
  have hηR:η≤R/16:=hη.2.trans (min_le_left _ _)
  have hηrest:η≤min (1:ℝ) (min ((R/32)/(Kloc+1)) ((1/1024:ℝ)/(Kloc+1))):=
    hη.2.trans (min_le_right _ _)
  have hη1:η≤1:=hηrest.trans (min_le_left _ _)
  have hηR':η≤(R/32)/(Kloc+1):=
    (hηrest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηA:η≤(1/1024:ℝ)/(Kloc+1):=
    (hηrest.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hKden:0<Kloc+1:=by positivity
  have hRcap:η*(Kloc+1)≤R/32:=(le_div_iff₀ hKden).mp hηR'
  have hAcap:η*(Kloc+1)≤(1/1024:ℝ):=(le_div_iff₀ hKden).mp hηA
  have hs:η^2≤η:=by nlinarith only [mul_nonneg hη.1.le (sub_nonneg.mpr hη1)]
  have hsq:=mul_le_mul_of_nonneg_left hs hKloc.le
  have hbudget:=mul_le_mul_of_nonneg_right hJK (sq_nonneg η)
  refine ⟨hηR,hη1,mul_pos hKloc (sq_pos_of_pos hη.1),le_min ?_ ?_,?_⟩
  · nlinarith only [hsq,hRcap,hη.1]
  · nlinarith only [hsq,hAcap,hη.1]
  · nlinarith only [hbudget]

end EulerLean.Patch.MaterialSmallScaleParameters
