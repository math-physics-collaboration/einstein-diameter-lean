import EinsteinSmallDiameter.Approx.Forms

/-!
# The core structure on `N × Y` (the core-structure lemma)

On the core cover `CoreCover = {(n, y) ∈ ℝ³ × Y : g_s r_Y(y) < r₁}` (`n` = coordinates of the
Heisenberg group `N = N_σ`, as in `Construction/Core.lean`):
* `λ¹ = L_T(dn¹ − n² dn³)`, `λ² = L₂ dn²`, `λ³ = L₃ dn³` (restriction of `e¹, e², e³` to `N`),
  so `dλ¹ = −2m̃ λ²³` (in the scaling of `Params`);
* `W_i` the Atiyah–Hitchin triple pulled back from `Y` (`AH2`);
* `φ_prod = λ¹²³ + Σᵢ λⁱ ∧ Wᵢ` and its dual `ψ_prod = ½ W₁∧W₁ + λ²³∧W₁ + λ³¹∧W₂ + λ¹²∧W₃`
  (`½W₁∧W₁ = vol_Y` by AH2);
* the correction `φ₁` of the core-structure lemma is introduced through the existence statement
  `exists_coreCorrection` (its explicit formula `−2λ³¹∧μ₂ − 2λ¹²∧μ₃ + Ψ` needs the Killing fields of
  the `SO(3)` action); only the properties listed there are used downstream.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

variable (P : Params) (AH : AtiyahHitchinData)

/-- The coordinate 1-form `dn^j` on `ℝ³`, as an element of `Λ¹(ℝ³)*`. -/
noncomputable def dn (j : Fin 3) : E3 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E3 ℝ (0 : Fin 1) (EuclideanSpace.proj j)

/-- The left-invariant coframe `λ¹, λ², λ³` of `N` as rough 1-forms on `ℝ³`. -/
noncomputable def lamN (i : Fin 3) : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 1 := fun n ↦
  match i with
  | 0 => P.LT • (dn 0 - (n 1) • dn 2)
  | 1 => P.L2 • dn 1
  | 2 => P.L3 • dn 2

/-- `λⁱ` pulled back to the core cover (projection to the `ℝ³` factor). -/
noncomputable def lam (i : Fin 3) (q : CoreCover P AH) : Alt 1 :=
  atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) (lamN P i)) q

/-- `g_s² Wᵢ` pulled back to the core cover (projection to the `Y` factor; `Y` carries the metric
`g_s² g_Y` of the Atiyah–Hitchin manifold scaled so that its circle has length `2πg_s`). -/
noncomputable def Wc (i : Fin 3) (q : CoreCover P AH) : Alt 2 :=
  P.gs ^ 2 • atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P AH ↦ q.1.2) (AH.W i).val) q

/-- The product structure `φ_prod = λ¹²³ + Σᵢ λⁱ ∧ Wᵢ` on `N × Y`. -/
noncomputable def phiProd : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3 := fun q ↦
  (w12 (lam P AH 0 q) (w11 (lam P AH 1 q) (lam P AH 2 q)) +
    ∑ i : Fin 3, w12 (lam P AH i q) (Wc P AH i q) : Alt 3)

/-- `ψ_prod = ⋆φ_prod = ½W₁∧W₁ + λ²³∧W₁ + λ³¹∧W₂ + λ¹²∧W₃`. -/
noncomputable def psiProd : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 4 := fun q ↦
  ((1 / 2 : ℝ) • ContinuousAlternatingMap.wedge (k := 2) (l := 2) (Wc P AH 0 q) (Wc P AH 0 q) +
    ContinuousAlternatingMap.wedge (k := 2) (l := 2) (w11 (lam P AH 1 q) (lam P AH 2 q)) (Wc P AH 0 q) +
    ContinuousAlternatingMap.wedge (k := 2) (l := 2) (w11 (lam P AH 2 q) (lam P AH 0 q)) (Wc P AH 1 q) +
    ContinuousAlternatingMap.wedge (k := 2) (l := 2) (w11 (lam P AH 0 q) (lam P AH 1 q)) (Wc P AH 2 q) :
    Alt 4)

end Approx
end EinsteinSmallDiameter
