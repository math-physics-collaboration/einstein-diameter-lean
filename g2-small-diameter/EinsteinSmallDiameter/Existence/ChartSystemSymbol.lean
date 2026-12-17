import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.DTFactor
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux2

/-!
# Decomposition of `chart_symbol_system` (pointwise symbol of `𝒟_𝖳`), in small lemmas

The symbol is defined
CONCRETELY through the model operator `dTComponents`, so no sign or ordering convention of
`mextDeriv`, `starφ` or `gaugeForm` has to be matched by hand:
* `symDT w j ζ₀ := dTComponents (const w) (p ↦ pⱼ ζ₀) 0` (the coefficient of `∂ⱼ`),
* `symBDT w L ζ₀ := dTComponents (p ↦ w + L p) (const ζ₀) 0` (the zero-order part).
`chart_symbol_system` then follows from the lemmas below (assembly: take
`symA w j := cg ∘ symDT w j ∘ cf⁻¹`, `symB w L := cg ∘ symBDT w L ∘ cf⁻¹` as CLMs via
`symDT_linear`, `symBDT_linear`; `symK, symG` from `exists_dirac_factor`; bounds from
`symbol_bounds_admissible`).
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The coefficient of `∂ⱼ` in `𝒟_{𝖳,w}` (constant background `w`), applied to `ζ₀`. -/
noncomputable def symDT (w : Alt 3) (j : Fin 7) (ζ₀ : Alt 3) : Alt 4 × Alt 5 × Alt 1 :=
  dTComponents (M := E7) (fun _ => w)
    (fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • ζ₀) 0

/-- The zero-order part of `𝒟_{𝖳,bg}` at a point where `bg = w`, `Dbg = L`, applied to `ζ₀`. -/
noncomputable def symBDT (w : Alt 3) (L : E7 →L[ℝ] Alt 3) (ζ₀ : Alt 3) : Alt 4 × Alt 5 × Alt 1 :=
  dTComponents (M := E7) (fun p => w + L p) (fun _ => ζ₀) 0

/-- **Lemma S1 (linearity).** For positive `w`, `ζ₀ ↦ symDT w j ζ₀` and `ζ₀ ↦ symBDT w L ζ₀` are
linear. Proof: `mextDeriv` is additive and homogeneous on `C¹` forms (`TauCeti.mextDeriv_add`,
`mextDeriv_smul`-type lemmas), `fderiv ℝ Theta w` is linear, `opTφ w` linear, `gaugeForm` linear in
the form (unfold `gaugeFun`, `codiff3`, `inner2φ`, `inner3φ`). -/
theorem symDT_linear {w : Alt 3} (hw : IsPositive w) (j : Fin 7) (L : E7 →L[ℝ] Alt 3) :
    IsLinearMap ℝ (symDT w j) ∧ IsLinearMap ℝ (symBDT w L) :=
  ⟨csym_symDT_linear hw j, csym_symBDT_linear hw L⟩

/-- **Lemma S2 (first-order structure).** For a `C²` background `bg`, positive on the open `U`, and a
`C¹` form `ζ` on `U`: `dTComponents bg ζ p = ∑ⱼ symDT (bg p) j (∂ⱼζ(p)) + symBDT (bg p) (Dbg p) (ζ p)`.
Proof: each component at `p` depends only on the 1-jets `(bg p, Dbg p, ζ p, Dζ p)` (coordinate
formula of `mextDeriv` on the model space: `chartReading_mextDeriv` with `Φ = id` gives Mathlib's
`extDeriv`, `extDeriv_apply`/`fderiv` description), linearly in `(ζ p, Dζ p)`, with `Dζ` multiplied
only by functions of `bg p` (chain rule `fderiv_Theta`, `contDiffOn_Theta`) and `Dbg` multiplied only by
`ζ p`; evaluating on the 1-jets of the test pairs defining `symDT`, `symBDT` identifies the two parts.
-/
theorem dTComponents_first_order {U : Set E7} (hU : IsOpen U) (bg ζ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
    (hbg : ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) bg p) U)
    (hpos : ∀ p ∈ U, IsPositive (atPoint (k := 3) bg p))
    (hζ : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ζ p) U) {p : E7} (hp : p ∈ U) :
    dTComponents bg ζ p =
      ∑ j, symDT (atPoint (k := 3) bg p) j
          (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p (EuclideanSpace.single j 1)) +
        symBDT (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
          (atPoint (k := 3) ζ p) := by
  have hbgd : DifferentiableAt ℝ (fun p : E7 => atPoint (k := 3) bg p) p :=
    ((hbg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp))
  have hζd : DifferentiableAt ℝ (fun p : E7 => atPoint (k := 3) ζ p) p :=
    ((hζ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp))
  have hw := hpos p hp
  rw [csym_dT_jet hw hbgd hζd]
  have hsum : ∑ j, symDT (atPoint (k := 3) bg p) j
      (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p (EuclideanSpace.single j 1)) =
      csymPhi0 (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p) := by
    have hsingle : ∀ j : Fin 7, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) = E7.e j := by
      intro j
      refine (E7.ext fun i => ?_).symm
      show (if i = j then (1:ℝ) else 0) = (EuclideanSpace.single j (1:ℝ) : EuclideanSpace ℝ (Fin 7)) i
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    set D := fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p with hD
    have hDz : D = ∑ j, (E7.coord j).smulRight (D (E7.e j)) := by
      ext1 v
      conv_lhs => rw [E7.eq_sum_e v]
      simp [map_sum, map_smul]
    have key : ∀ (t : Finset (Fin 7)) (f : Fin 7 → E7 →L[ℝ] Alt 3),
        csymPhi0 (atPoint (k := 3) bg p) (∑ j ∈ t, f j) = ∑ j ∈ t, csymPhi0 (atPoint (k := 3) bg p) (f j) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simpa using csymPhi0_zero _
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, csymPhi0_add, ih]
    conv_rhs => rw [hDz, key]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsingle j]
    exact csym_symDT_eq hw j _
  rw [hsum]
  show _ = csymPhi0 _ _ + csymSymBDT _ _ _
  rw [csym_symBDT_eq hw, add_comm]

/-- **Lemma S3 (smoothness in the background).** `w ↦ symDT w j ζ₀` and `(w, L) ↦ symBDT w L ζ₀` are
`C^∞` on the positive forms (for each fixed `ζ₀`; with S1 this gives smoothness of the CLM-valued
maps since `Alt 3` is finite-dimensional, `contDiffOn_clm_apply`). Proof: S2-type explicit formula:
the symbol is built from `fderiv ℝ Theta w` (`contDiffOn_Theta`), `opTφ w`, `starφ w`, `inner2φ w`
(smooth through `frame`; frame independence `G2Frame.lean` + `exists_local_frame`). -/
theorem symDT_smooth (j : Fin 7) (ζ₀ : Alt 3) :
    ContDiffOn ℝ ∞ (fun w => symDT w j ζ₀) {w | IsPositive w} ∧
      ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symBDT q.1 q.2 ζ₀)
        ({w | IsPositive w} ×ˢ univ) := by
  refine ⟨(csym_symDT_smooth j ζ₀).congr fun w hw => csym_symDT_eq hw j ζ₀, ?_⟩
  exact (csym_symBDT_smooth ζ₀).congr fun q hq => csym_symBDT_eq hq.1 q.2 ζ₀

end Existence
end EinsteinSmallDiameter
