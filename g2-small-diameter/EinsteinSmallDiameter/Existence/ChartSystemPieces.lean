import EinsteinSmallDiameter.Existence.Data
import EinsteinSmallDiameter.Existence.ThetaSmooth
import EinsteinSmallDiameter.Existence.WeakExtDeriv

/-!
# Pieces of the quasilinear model system (lemma CS3 `model_nonlinear_system`, split)

`model_nonlinear_system` (`ChartSystem.lean`, which may import this file: it imports only `Data` and `ThetaSmooth`) is the assembly of three ingredients; the two analytic
ones are stated here as separate lemmas, so that the assembly is bookkeeping only:

* `theta_fderiv_lipschitz_admissible` — uniform positivity margin and Lipschitz bound of `DΘ` around
  the compact admissible set (gives `‖Ê(p,w)‖ ≤ C_E‖w‖` and the radius `r_E`);
* `mextDeriv_mextDeriv_eq_zero_of_C1` — `d∘d = 0` for a `C¹` form whose `d` is again `C¹` on an open
  set of `ℝ⁷` (gives the second row group `d(Θ(bg+ũ)) = 0` from `d(bg+ũ) = τΘ(bg+ũ)`);
* the coefficient bookkeeping (`A, K, g` from `chart_symbol_system`, `Ê, B̂, f̂` by the chain rule
  `contDiffOn_Theta`) remains in `model_nonlinear_system` itself.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma CS3a (uniform margin and Lipschitz bound of `DΘ` near the admissible set).** For every
`C` there are `r > 0` and `L ≥ 0` such that for every positive `w` with metric between `C⁻¹` and `C`
and every `z` with `‖z‖ ≤ r`: `w + z` is positive and `‖DΘ_{w+z} - DΘ_w‖ ≤ L‖z‖`.
Proof: as `ThetaSmooth.quadratic_estimate`: the admissible set is compact (`isCompact_admissible`)
inside the open set of positive forms (`isOpen_setOf_isPositive`), so a closed `2r`-thickening is a
compact subset of it; `fderiv ℝ Theta` is `C¹` there (`contDiffOn_Theta`), hence Lipschitz on the
convex segments `[w, w+z]` (`Convex.norm_image_sub_le_of_norm_fderivWithin_le`). -/
theorem theta_fderiv_lipschitz_admissible (C : ℝ) :
    ∃ r > 0, ∃ L ≥ 0, ∀ w : Alt 3, IsPositive w →
      (∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2) →
      ∀ z : Alt 3, ‖z‖ ≤ r → IsPositive (w + z) ∧
        ‖fderiv ℝ Theta (w + z) - fderiv ℝ Theta w‖ ≤ L * ‖z‖ := by
  set K : Set (Alt 3) := {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} with hKdef
  have hK : IsCompact K := isCompact_admissible C
  have hKpos : ∀ w ∈ K, IsPositive w := fun w hw => hw.1
  set P : Set (Alt 3) := {w : Alt 3 | IsPositive w} with hPdef
  have hP : IsOpen P := isOpen_setOf_isPositive
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hP hKpos
  set K' := cthickening δ K with hK'
  have hK'c : IsCompact K' :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hΘ : ContDiffOn ℝ 2 Theta P := contDiffOn_Theta.of_le (by norm_cast)
  have hDΘ : ContDiffOn ℝ 1 (fderiv ℝ Theta) P := hΘ.fderiv_of_isOpen hP (by norm_num)
  have hloc : LocallyLipschitzOn K' (fderiv ℝ Theta) := by
    intro x hx
    obtain ⟨L, t, ht, hl⟩ := (hDΘ.contDiffAt (hP.mem_nhds (hKδ hx))).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK'c
  refine ⟨δ, hδ, (L : ℝ), L.2, fun w hw hmet z hz => ?_⟩
  have hwK : w ∈ K := ⟨hw, hmet⟩
  have hball : w + z ∈ K' :=
    mem_cthickening_of_dist_le (w + z) w δ K hwK (by rwa [dist_eq_norm, add_sub_cancel_left])
  refine ⟨hKδ hball, ?_⟩
  have := hL.dist_le_mul (w + z) hball w (self_subset_cthickening K hwK)
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
  simpa using this

/-- Helper: for a `C¹` form on an open set, `extDeriv` is continuous there. -/
theorem pieces_continuousOn_extDeriv {k : ℕ} {U : Set E7} (hU : IsOpen U) {f : E7 → Alt k}
    (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (extDeriv f) U := by
  have h1 : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have h2 := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ (n := k)).continuous.comp_continuousOn h1
  refine h2.congr (fun x _ => ?_)
  simp [extDeriv]

/-- **Lemma CS3b (`d ∘ d = 0` for `C¹` forms with `C¹` differential, model space).** On an open
`U ⊆ ℝ⁷`, if the `k`-form `β` is `C¹` on `U` and `dβ` is `C¹` on `U`, then `d(dβ) = 0` on `U`.
Proof: mollify `β` (`ContDiffBump`, convolution on a ball inside `U`), `d∘d = 0` for smooth forms
(`TauCeti.mextDeriv_mextDeriv`-type lemma or symmetry of second derivatives in the coordinate
formula), `dβ_ε → dβ` in `C¹` locally uniformly because `dβ` is `C¹` (mollification commutes with
`d` on the model space), hence `d(dβ_ε) → d(dβ)` pointwise; alternatively integrate against test
forms (`HasWeakExtDerivOn.weak_zero` and uniqueness of weak derivatives for continuous `d(dβ)`). -/
theorem mextDeriv_mextDeriv_eq_zero_of_C1 {k : ℕ} (U : Set E7) (hU : IsOpen U)
    (β : TauCeti.RoughForm 𝓘₇ E7 ℝ k)
    (hβ : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := k) β p) U)
    (hdβ : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := k + 1) (TauCeti.mextDeriv β) p) U) :
    ∀ p ∈ U, atPoint (k := k + 2) (TauCeti.mextDeriv (TauCeti.mextDeriv β)) p = 0 := by
  have e1 : (fun p : E7 => atPoint (k := k + 1) (TauCeti.mextDeriv β) p) = extDeriv (fun p : E7 => atPoint (k := k) β p) := by
    funext p
    exact TauCeti.mextDeriv_eq_extDeriv β p
  have hw1 : HasWeakExtDerivOn U (fun p : E7 => atPoint (k := k) β p)
      (fun p : E7 => atPoint (k := k + 1) (TauCeti.mextDeriv β) p) := by
    rw [e1]; exact hasWeakExtDerivOn_extDeriv hU hβ
  have hw0 := HasWeakExtDerivOn.weak_zero hU hβ.continuousOn hdβ.continuousOn hw1
  have hw2 := hasWeakExtDerivOn_extDeriv hU hdβ
  have heq := HasWeakExtDerivOn.eqOn hU (pieces_continuousOn_extDeriv hU hdβ)
    continuousOn_const hw2 hw0
  intro p hp
  have := heq hp
  have e2 : atPoint (k := k + 2) (TauCeti.mextDeriv (TauCeti.mextDeriv β)) p =
      extDeriv (fun p : E7 => atPoint (k := k + 1) (TauCeti.mextDeriv β) p) p :=
    TauCeti.mextDeriv_eq_extDeriv _ p
  rw [e2]; exact this

end Existence
end EinsteinSmallDiameter
