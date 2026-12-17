import EinsteinSmallDiameter.Approx.AtlasEndAux2
import EinsteinSmallDiameter.Approx.CFBoundAux4
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux6
import EinsteinSmallDiameter.Approx.AtlasPartsAux2

/-!
# Core end kernel clause, auxiliary 4: the cut-off term

`aek_cutoff_holder`: `p ↦ χ(g_s|x₀ + κ ghX3(wProj p)|/(2R))` has `C^{2,0}` norm `≤ C` on `B(0, c₀)`, with `C` universal, as soon as
`|x(p)| ≥ 7|x₀|/8` there and `s ≤ g_s|x₀|`, `c₀ ≤ 1`: either `g_s|x| ≥ 4R` on the whole ball (the term vanishes) or
`s ≤ 32R/7` and the dilation `s/(16R) ≤ 2/7` is bounded (chain rule through the fixed `cutN` of `ℝ³`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv Models BulkTorsion AHEndModel

theorem aek_affine_jets {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : G → F} (hΨ : ContDiff ℝ ∞ Ψ) (c₀ : G)
    (L : E →L[ℝ] G) (j : ℕ) (v : E) :
    ‖iteratedFDeriv ℝ j (fun v => Ψ (c₀ + L v)) v‖ ≤ ‖iteratedFDeriv ℝ j Ψ (c₀ + L v)‖ * ‖L‖ ^ j := by
  have hΨ' : ContDiff ℝ ∞ (fun y => Ψ (c₀ + y)) := hΨ.comp (contDiff_const.add contDiff_id)
  have h1 := L.iteratedFDeriv_comp_right (f := fun y => Ψ (c₀ + y)) hΨ' v (i := j) (by exact_mod_cast le_top)
  have e : (fun v => Ψ (c₀ + L v)) = (fun y => Ψ (c₀ + y)) ∘ L := rfl
  rw [e, h1, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_rfl

theorem aek_cutoff_holder : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (P : Params) (x₀ : E3) (s R c₀ : ℝ), 0 < R → 0 < s →
    s ≤ P.gs * ‖x₀‖ → (∀ p ∈ ball (0 : E7) c₀, 7 / 8 * ‖x₀‖ ≤ ‖x₀ + ghκ P s • ghX3 (wProj p)‖) →
    holderENormOn 2 0 (ball (0 : E7) c₀)
      (fun p => cutoff (P.gs * ‖x₀ + ghκ P s • ghX3 (wProj p)‖ / (2 * R))) ≤ ENNReal.ofReal Cc := by
  obtain ⟨Cf, hCf0, hCf⟩ := (hasCompactSupport_cutN (E := E3)).exists_bound_iteratedFDeriv
    (contDiff_cutN (E := E3)) 2
  refine ⟨5 * (Cf * 1), by positivity, fun P x₀ s R c₀ hR hs hsle hx => ?_⟩
  have hg := P.gs_pos
  by_cases hcase : 4 * R ≤ 7 / 8 * (P.gs * ‖x₀‖)
  · have hz : ∀ p ∈ ball (0 : E7) c₀, cutoff (P.gs * ‖x₀ + ghκ P s • ghX3 (wProj p)‖ / (2 * R)) = 0 := by
      intro p hp
      refine cutoff_of_ge ((le_div_iff₀ (by positivity)).2 ?_)
      have := mul_le_mul_of_nonneg_left (hx p hp) hg.le
      nlinarith
    rw [holderENormOn_congr_open 2 0 isOpen_ball hz, apa_holder_zero]
    exact bot_le
  · rw [not_le] at hcase
    have hsR : s ≤ 32 / 7 * R := by nlinarith
    set L : E7 →L[ℝ] E3 := ((P.gs * ghκ P s / (2 * R)) • ghX3).comp wProj with hL
    set c : E3 := (P.gs / (2 * R)) • x₀ with hc
    have hκ : P.gs * ghκ P s = 1 / 8 * s := by unfold ghκ; field_simp
    have hLn : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, hL]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, norm_smul]
      have h1 : ‖ghX3 (wProj v)‖ ≤ ‖v‖ := (norm_ghX3_le_X1 _).trans (prc_wProj_norm_le v)
      have h2 : ‖P.gs * ghκ P s / (2 * R)‖ ≤ 1 := by
        rw [hκ, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
        nlinarith
      calc ‖P.gs * ghκ P s / (2 * R)‖ * ‖ghX3 (wProj v)‖ ≤ 1 * ‖v‖ := by gcongr
        _ = ‖v‖ := one_mul _
    have hf : ∀ p : E7, cutoff (P.gs * ‖x₀ + ghκ P s • ghX3 (wProj p)‖ / (2 * R)) = cutN (c + L p) := by
      intro p
      have e : c + L p = (P.gs / (2 * R)) • (x₀ + ghκ P s • ghX3 (wProj p)) := by
        simp only [hc, hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_add, smul_smul]
        congr 2
        field_simp
      rw [e]
      unfold cutN
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      congr 1
      field_simp
    have hfun : (fun p => cutoff (P.gs * ‖x₀ + ghκ P s • ghX3 (wProj p)‖ / (2 * R))) = fun p => cutN (c + L p) :=
      funext hf
    rw [hfun]
    refine (holder_of_jets_X1 (j := 2) (B := Cf * 1) (by positivity) ?_).trans (le_of_eq ?_)
    · intro i hi p _
      refine (aek_affine_jets (contDiff_cutN (E := E3)) c L i p).trans ?_
      have h1 := hCf i hi (c + L p)
      have h2 : ‖L‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hLn
      calc _ ≤ Cf * 1 := by
            exact mul_le_mul h1 h2 (by positivity) hCf0
        _ = Cf * 1 := rfl
    · norm_num

end Approx
end EinsteinSmallDiameter
