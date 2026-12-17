import EinsteinSmallDiameter.Approx.Phi1RefReadingAux4

/-!
# Phi1RefReadingAux5: reading of `λⁱ` in a `rawChart`, and the explicit scaled reading of `φ_prod`
in a compact-part chart.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- Reading of the `ℝ³`-pull-back `LamX j` in a `rawChart`: `(λʲ)_{a + T p} ∘ T`. -/
theorem pr2_reading_LamX (P : Params) (AH : AtiyahHitchinData) (a : E3) (T : E7 →L[ℝ] E3) (f : E4 → AH.Y)
    (p : E7) (hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ f (wProj p)) (j : Fin 3) :
    chartReading (rawChart AH a T f) (LamX P AH j) p =
      (lamN P j (a + T p)).compContinuousLinearMap T := by
  have hΦ : ContMDiffAt 𝓘₇ 𝓘₇ ∞ (rawChart AH a T f) p := rawChart_contMDiffAt AH a T f p hf
  have hsn : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × AH.Y → E3) (rawChart AH a T f p) :=
    ((pr2_contMDiff_fst AH).mdifferentiable (by simp)) _
  have hc : mfderiv 𝓘₇ 𝓘(ℝ, E3) (Prod.fst ∘ rawChart AH a T f) p = T := by
    have e : (Prod.fst ∘ rawChart AH a T f : E7 → E3) = fun v ↦ a + T v := rfl
    rw [e, mfderiv_eq_fderiv]
    exact (T.hasFDerivAt.const_add a).fderiv
  have hc2 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘(ℝ, E3)) p hsn (hΦ.mdifferentiableAt (by simp))
  unfold chartReading LamX
  ext v
  show (TauCeti.mpullback 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × AH.Y → E3) (lamN P j) (rawChart AH a T f p))
    (fun i => mfderiv 𝓘₇ 𝓘₇ (rawChart AH a T f) p (v i)) = (lamN P j (a + T p)) (fun i => T (v i))
  rw [TauCeti.mpullback_apply]
  congr 1
  funext i
  have := congrArg (fun L => L (v i)) (hc2.symm.trans hc)
  exact this

/-- the coordinate covector `u ↦ uᵐ` as a `1`-form on `ℝ⁷`. -/
noncomputable def tfm (m : Fin 7) : Alt 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord m)

/-- the scaled reading `s⁻¹ (λʲ)` in a chart of the shape `rawChart n₀ (chartT P n₀ s) _` at `p`, with
`c = s L_T /(L₂ L₃)`: `λ⁰ ↦ dt¹ − c t² dt³`, `λ¹ ↦ dt²`, `λ² ↦ dt³` (`tⁱ = ` coordinate `i` of `ℝ⁷`). -/
noncomputable def lamS (c : ℝ) (j : Fin 3) (p : E7) : Alt 1 :=
  match j with
  | 0 => tfm 1 + (-(c * E7.coord 2 p)) • tfm 3
  | 1 => tfm 2
  | 2 => tfm 3

theorem lamN_apply (P : Params) (n : E3) (u : Fin 1 → E3) :
    lamN P 0 n u = P.LT * (u 0 0 - n 1 * u 0 2) ∧ lamN P 1 n u = P.L2 * u 0 1 ∧ lamN P 2 n u = P.L3 * u 0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
    rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rfl
  · simp only [lamN, dn, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rfl

theorem chartT_coords (P : Params) (n₀ : E3) (s : ℝ) (w : E7) :
    chartT P n₀ s w 0 = s / P.LT * E7.coord 1 w + n₀ 1 * (s / P.L3 * E7.coord 3 w) ∧
    chartT P n₀ s w 1 = s / P.L2 * E7.coord 2 w ∧ chartT P n₀ s w 2 = s / P.L3 * E7.coord 3 w := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [chartT, nMulL, lamScale, tProj]


theorem lamS_apply (c : ℝ) (p : E7) (v : Fin 1 → E7) :
    lamS c 0 p v = E7.coord 1 (v 0) + (-(c * E7.coord 2 p)) * E7.coord 3 (v 0) ∧
    lamS c 1 p v = E7.coord 2 (v 0) ∧ lamS c 2 p v = E7.coord 3 (v 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lamS, tfm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rfl
  · rfl
  · rfl

theorem reading_lam_cpt (P : Params) (n₀ : E3) (s : ℝ) (p : E7) (j : Fin 3) :
    (lamN P j (n₀ + chartT P n₀ s p)).compContinuousLinearMap (chartT P n₀ s) =
      s • lamS (s * P.LT / (P.L2 * P.L3)) j p := by
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  ext v
  show (lamN P j (n₀ + chartT P n₀ s p)) (fun i => chartT P n₀ s (v i)) = s * (lamS _ j p) v
  obtain ⟨c0, c1, c2⟩ := chartT_coords P n₀ s (v 0)
  obtain ⟨d0, d1, d2⟩ := chartT_coords P n₀ s p
  obtain ⟨l0, l1, l2⟩ := lamN_apply P (n₀ + chartT P n₀ s p) (fun i => chartT P n₀ s (v i))
  obtain ⟨m0, m1, m2⟩ := lamS_apply (s * P.LT / (P.L2 * P.L3)) p v
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [l0, m0]
    simp only [PiLp.add_apply, c0, c2, d1]
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [l1, m1]
    simp only [c1]
    field_simp
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [l2, m2]
    simp only [c2]
    field_simp

end Phi1RR2
end Approx
end EinsteinSmallDiameter
