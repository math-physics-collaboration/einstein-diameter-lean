import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Ode
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Loc

/-!
# JC2a: local formula for the other-family coefficients `otherCoef` (here `otherC`) along the chart

For `F ≠ Fm` and `ξ` in the wide tube `|X| < 3L_T/8` of the chart, there are a lattice point `mn0` and a neighbourhood of `ξ`
on which
`otherC P F i j (Ψ̂ ξ') = s_i s_j · PhiAB P mn0 (π i) (π j) (Θ̂ ξ')`,
`Θ̂ = thetaHat P Fm F mn0 n₀ = X_{mn0} ∘ ψ_F ∘ Ψ̂ : NX → E3` (the array coordinates; it satisfies the frame ODE of JO1, hence
`‖D^mΘ̂‖ ≤ C L_T^{1−m}`: `CoefAux2a.thetaHat_jets`), with `Θ̂ ξ'` at distance `≥ 3L_T/8` from the charges `2c L_T e_z`
(`tubes_disjointW`: the planes of `F` are at distance `≥ 3L_T/8` from the base plane tube). The explicit function `PhiAB` is
defined in `Gauge8ExtLeavesCoefAux2a_Loc.lean` (`Rform − ⋆_⊥dσloc`, built from `Hb`, `Tarr`, `blkMain`, `blkTail`).
Files: `_Ode` (`thetaHat`, `thetaHat_fderiv`, `thetaHat_jets`), `_Loc` (`PhiAB`, `gsigma_local`).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux2a

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- Same body as `GaugeExtX.otherCoef` (defined in `Gauge8ExtLeavesCoef.lean`, which will import this development; the two are
definitionally equal, `rfl`). -/
noncomputable def otherC (P : Params) (F : Fam) (i j : Fin 6) (z : E6) : ℝ :=
  pullC (CD.psiE F) (fun v ↦ Gsigma P (toE6.symm v)) z ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

/-- The planes of a family `F ≠ Fm` are at distance `≥ 3L_T/8` of every point of the wide tube of the chart (all `mn`
of the hypothesis form of `Rc_local`/`hz_transport`, for `ρ = 3L_T/8`). -/
theorem chart_planes_far (P : Params) (Fm F : Fam) (hF : F ≠ Fm) (n₀ : E3) (ξ : NX) (hξ : ‖ξ.2‖ < 3 * P.LT / 8) :
    ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      3 * P.LT / 8 ≤ Real.sqrt ((P.L2 * (toE6.symm (psiE F (psiHat P Fm n₀ ξ))).y4 - P.L2 * a) ^ 2 +
        (P.L3 * (toE6.symm (psiE F (psiHat P Fm n₀ ξ))).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm (psiE F (psiHat P Fm n₀ ξ))).y6 - c - (toE6.symm (psiE F (psiHat P Fm n₀ ξ))).y2 *
          ((toE6.symm (psiE F (psiHat P Fm n₀ ξ))).y5 - b) -
          (toE6.symm (psiE F (psiHat P Fm n₀ ξ))).y3 * ((toE6.symm (psiE F (psiHat P Fm n₀ ξ))).y4 - a))) ^ 2) := by
  have hLT := P.LT_pos
  have hpl : ∀ p : PlaneIdx, p.F = F → 3 * P.LT / 8 ≤ rPlane P.L2 P.L3 P.LT p (toE6.symm (psiHat P Fm n₀ ξ)) := by
    intro p hp
    by_contra hlt
    push_neg at hlt
    have hpq : p ≠ BulkTorsion.basePlane Fm := fun h => hF (by rw [← hp, h]; rfl)
    have hq : rPlane P.L2 P.L3 P.LT (BulkTorsion.basePlane Fm) (toE6.symm (psiHat P Fm n₀ ξ)) < 3 * P.LT / 8 := by
      rw [JFAux.toE6_symm_psiHat]
      have this : rPlane P.L2 P.L3 P.LT (BulkTorsion.basePlane Fm) (chartF P Fm (nxPt P n₀ ξ).1 (nxPt P n₀ ξ).2) =
          ‖(nxPt P n₀ ξ).2‖ := npd_rPlane_chartF P Fm (nxPt P n₀ ξ).1 (nxPt P n₀ ξ).2
      rw [this]
      exact hξ
    exact tubes_disjointW hLT P.L2_ge P.L3_ge hpq (toE6.symm (psiHat P Fm n₀ ξ)) hlt hq
  have := hz_transport P F (toE6.symm (psiHat P Fm n₀ ξ)) (3 * P.LT / 8) hpl
  simpa only [Equiv.apply_symm_apply] using this

/-- The array coordinates `Θ̂ ξ` stay at distance `≥ 3L_T/8` from the charges. -/
theorem thetaHat_charge_dist (P : Params) (Fm F : Fam) (hF : F ≠ Fm) (mn0 : ℤ × ℤ) (n₀ : E3) (ξ : NX)
    (hξ : ‖ξ.2‖ < 3 * P.LT / 8) (c : ℤ) :
    3 * P.LT / 8 ≤ ‖thetaHat P Fm F mn0 n₀ ξ - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
  have h := chart_planes_far P Fm F hF n₀ ξ hξ (2 * mn0.1) (2 * mn0.2) (2 * c) (by omega) (by omega) (by omega)
  have e := norm_Xarr_sub P (2 * mn0.1) (2 * mn0.2) (2 * c) (toE6.symm (psiE F (psiHat P Fm n₀ ξ)))
  push_cast at e h
  unfold thetaHat
  rw [show ((2 * c : ℝ) * P.LT) = (2 * (c : ℝ)) * P.LT from rfl, e]
  exact h

/-- **JC2a (local formula).** -/
theorem otherCoef_local (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (hF : F ≠ Fm) (n₀ : E3) (i j : Fin 6)
    (ξ : NX) (hξ : ‖ξ.2‖ < 3 * P.LT / 8) :
    ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 3 / 4 ∧
      ∀ᶠ ξ' in nhds ξ, ‖ξ'.2‖ < 3 * P.LT / 8 ∧
        ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ'))) - latPt mn0‖ < 7 / 8 ∧
        otherC P F i j (psiHat P Fm n₀ ξ') =
          psiSign F i * psiSign F j *
            PhiAB P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ') := by
  have hLT := P.LT_pos
  obtain ⟨mn0, N, hNo, hzN, hmn0, hN⟩ := gsigma_local P h23 (psiE F (psiHat P Fm n₀ ξ)) (3 * P.LT / 8) (by positivity)
    (chart_planes_far P Fm F hF n₀ ξ hξ)
  refine ⟨mn0, hmn0, ?_⟩
  have hc : Continuous (fun ξ' : NX => psiE F (psiHat P Fm n₀ ξ')) :=
    ((contDiff_psiE F).comp (contDiff_psiHat P Fm n₀)).continuous
  have h1 : ∀ᶠ ξ' in nhds ξ, psiE F (psiHat P Fm n₀ ξ') ∈ N := hc.continuousAt.eventually (hNo.mem_nhds hzN)
  have h2 : ∀ᶠ ξ' in nhds ξ, ‖ξ'.2‖ < 3 * P.LT / 8 :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hξ
  filter_upwards [h1, h2] with ξ' hξ'N hξ'2
  obtain ⟨hb, -, hG⟩ := hN _ hξ'N
  refine ⟨hξ'2, hb, ?_⟩
  unfold otherC
  rw [pullC_frame_eval, hG]
  rfl

end CoefAux2a
end GaugeExtX
end Approx
end EinsteinSmallDiameter
