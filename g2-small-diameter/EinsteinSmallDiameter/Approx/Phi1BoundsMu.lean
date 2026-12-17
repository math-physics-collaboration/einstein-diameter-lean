import EinsteinSmallDiameter.Approx.CoreCorrectionPsi
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxKill

/-!
# C³ bounds of the core-correction primitives on the end, in the coordinates `z ∈ ℂ²`

On `{T < |z|²}` (`T ≥ max 4 R₁`), writing `compZ AH ω z a` for the components `ω(d endMap e_{a₁}, …)` of a rough form of
`Y` (`AtiyahHitchinEndAuxKill`), and `SymB 3 T w f` for `‖D^k f(z)‖ ≤ C |z|^{w-k}` (`k ≤ 3`):
* `symB_xiFlat`: `ξ₀^♭` has weight `3`;
* `symB_muForm`: `μ_i = ½(ι_{ξ_{i+1}}W_{i+2} − ι_{ξ_{i+2}}W_{i+1})` has weight `3`;
* `symB_psi`: `Ψ = −ξ₀^♭ ∧ W₀` has weight `5` (`= 3 + 2`).
Route: `ξ_j(endMap z) = d endMap (X_j z)` with `X_j` linear (`xi_endMap`), so `ξ_j^♭(e_a) = ∑_b (X_j z)_b P_{ba}(z)`,
`ι_{ξ_j}W_k(e_a) = ∑_b (X_j z)_b pullW_{ba}(z)`; weights of `P`, `pullW` from `metric_close`, `triple_close` against the model.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1Bounds
open Construction AHEndModel AHEndFacts AHEndAux CoreCorrectionAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (AH : AtiyahHitchinData)

/-- the generators `X_j` of `SU(2)` acting on `ℂ²` (so that `ξ_j(endMap z) = d endMap (X_j z)`), as continuous linear maps -/
noncomputable def Xlin (j : Fin 3) : C2 →L[ℝ] C2 :=
  match j with
  | 0 => matL 0 (Complex.I / 2) (Complex.I / 2) 0
  | 1 => matL 0 (1 / 2) (-1 / 2) 0
  | 2 => matL (Complex.I / 2) 0 0 (-Complex.I / 2)

theorem Xlin_apply (j : Fin 3) (z : C2) : Xlin j z = Xz j z := by
  fin_cases j <;> refine Prod.ext ?_ ?_ <;> simp [Xlin, Xz, matL_apply] <;> ring

theorem clm_expand {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : C2 →L[ℝ] F') (v : C2) :
    L v = ∑ b : Fin 4, ucoord b v • L (basis b) := by
  conv_lhs => rw [vec_expand v]
  simp only [map_sum, map_smul]

/-- `d endMap` of a vector, expanded in the real basis -/
theorem mfderiv_expand (z : C2) (v : C2) :
    mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v =
      ∑ b : Fin 4, ucoord b v • mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis b) :=
  clm_expand (F' := TangentSpace 𝓘₄ (AH.endMap z)) (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z) v

theorem W_contract (k : Fin 3) (z : C2) (v : C2) (u : TangentSpace 𝓘₄ (AH.endMap z)) :
    (AH.W k).val (AH.endMap z) (Matrix.vecCons (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v) ![u]) =
      ∑ b : Fin 4, ucoord b v *
        (AH.W k).val (AH.endMap z) (Matrix.vecCons (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis b)) ![u]) := by
  have e1 : ∀ x : TangentSpace 𝓘₄ (AH.endMap z), (AH.W k).val (AH.endMap z) (Matrix.vecCons x ![u]) =
      (ContinuousAlternatingMap.curryLeft ((AH.W k).val (AH.endMap z)) x) ![u] := fun x =>
    (ContinuousAlternatingMap.curryLeft_apply_apply _ x ![u]).symm
  rw [e1, mfderiv_expand AH z v]
  simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [e1]

theorem compZ_aForm (j k : Fin 3) (z : C2) (hz : AH.R₁ < sqNorm z) (a : Fin 1 → Fin 4) :
    compZ AH (aForm AH j k).val z a = contrW AH (Xlin j) k z (a 0) := by
  have h1 : (fun i : Fin 1 => mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis (a i))) =
      ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis (a 0))] := by
    funext i; fin_cases i; rfl
  unfold compZ
  show (TauCeti.RoughForm.interior (xi AH j) (AH.W k).val) (AH.endMap z) _ = _
  rw [TauCeti.RoughForm.interior_apply, h1, xi_endMap AH j z hz, ← Xlin_apply, W_contract]
  rfl

theorem compZ_xiFlat (z : C2) (hz : AH.R₁ < sqNorm z) (a : Fin 1 → Fin 4) :
    compZ AH (PsiParts.xiFlat AH) z a = contrM AH (Xlin 0) z (a 0) := by
  have h1 : compZ AH (PsiParts.xiFlat AH) z a =
      @inner ℝ (TangentSpace 𝓘₄ (AH.endMap z)) _ (xi AH 0 (AH.endMap z))
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis (a 0))) := rfl
  rw [h1, xi_endMap AH 0 z hz, ← Xlin_apply, mfderiv_expand AH z (Xlin 0 z)]
  simp only [contrM, pullMetric, sum_inner, real_inner_smul_left]

theorem compZ_W (k : Fin 3) (z : C2) (c : Fin 2 → Fin 4) :
    compZ AH (AH.W k).val z c = pullW (AH.W k) AH.endMap z (c 0) (c 1) := by
  unfold compZ pullW
  congr 1
  funext i; fin_cases i <;> rfl

theorem compZ_neg {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) (z : C2) (c : Fin k → Fin 4) :
    compZ AH (-om) z c = - compZ AH om z c := rfl

theorem compZ_muForm (i : Fin 3) (z : C2) (hz : AH.R₁ < sqNorm z) (a : Fin 1 → Fin 4) :
    compZ AH (muForm AH i).val z a = (1 / 2 : ℝ) *
      (contrW AH (Xlin (i + 1)) (i + 2) z (a 0) - contrW AH (Xlin (i + 2)) (i + 1) z (a 0)) := by
  rw [← compZ_aForm AH (i + 1) (i + 2) z hz a, ← compZ_aForm AH (i + 2) (i + 1) z hz a]
  rfl

variable {AH}

/-- **C³ bound of the Killing 1-form on the end.** `ξ_0^♭(e_a)` in the coordinates `z` is a symbol of weight `3`:
`|∂^k ξ_0^♭(e_a)(z)| ≤ C |z|^{3-k}`, `k ≤ 3`. -/
theorem symB_xiFlat {T : ℝ} (hT : 4 ≤ T) (hR : AH.R₁ ≤ T) (a : Fin 1 → Fin 4) :
    SymB 3 T 3 (fun z => compZ AH (PsiParts.xiFlat AH) z a) :=
  (symB_contrM AH hT hR (Xlin 0) (a 0)).congr (fun z hz =>
    (compZ_xiFlat AH z (lt_of_le_of_lt hR hz) a).symm)

/-- **C³ bound of `μ_i`.** `μ_i(e_a)` is a symbol of weight `3` on the end. -/
theorem symB_muForm {T : ℝ} (hT : 4 ≤ T) (hR : AH.R₁ ≤ T) (i : Fin 3) (a : Fin 1 → Fin 4) :
    SymB 3 T 3 (fun z => compZ AH (muForm AH i).val z a) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have h := ((symB_contrW AH hT hR (Xlin (i + 1)) (i + 2) (a 0)).sub hT1
    (symB_contrW AH hT hR (Xlin (i + 2)) (i + 1) (a 0))).smul_const hT1 (1 / 2 : ℝ)
  exact h.congr (fun z hz => by
    rw [compZ_muForm AH i z (lt_of_le_of_lt hR hz) a, smul_eq_mul])

/-- **C³ bound of `Ψ = -ξ_0^♭ ∧ W_0`** (weights `3 + 2`). -/
theorem symB_psi {T : ℝ} (hT : 4 ≤ T) (hR : AH.R₁ ≤ T) (c : Fin (1 + 2) → Fin 4) :
    SymB 3 T (3 + 2) (fun z => compZ AH
      (-(TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val)) z c) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have h := (symB_compZ_wedge AH hT1 (PsiParts.xiFlat AH) (AH.W 0).val (w1 := 3) (w2 := 2)
    (fun a => symB_xiFlat hT hR a)
    (fun b => (symB_pullW AH hT hR 0 (b 0) (b 1)).congr (fun z _ => (compZ_W AH 0 z b).symm)) c).neg hT1
  exact h.congr (fun z _ => (compZ_neg AH _ z c).symm)

end Phi1Bounds
end Approx
end EinsteinSmallDiameter
