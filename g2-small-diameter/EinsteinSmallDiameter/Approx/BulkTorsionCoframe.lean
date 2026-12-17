import EinsteinSmallDiameter.Approx.BulkTorsionAux
import EinsteinSmallDiameter.Approx.BulkTorsionAlg

/-!
# The coframe map on the bulk cover and pull-back algebra

`covAlt I p a` is the `a`-th covector of the coframe `(θ, e¹, …, e⁶)` at `p`, `coord_cofr` identifies it with the
coordinate of `cofr I p`, and `pullAlt_cofr_e1s` says that `cofr I p` pulls the standard `e^a` back to it.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

/-- the seven coframe covectors `θ, e¹, …, e⁶` at `p` -/
noncomputable def covAlt (I : ConstructionInput) (p : BulkCover I.D) : Fin 7 → Alt 1 :=
  Fin.cases (atPoint (thetaCover I.D).val p) (fun i ↦ eC i p)

theorem altToCov_apply (u : Alt 1) (w : E7) : altToCov u w = u ![w] := by
  have h := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).apply_symm_apply u
  unfold altToCov
  conv_rhs => rw [← h]
  rfl

theorem coord_cofr (I : ConstructionInput) (p : BulkCover I.D) (a : Fin 7) (w : E7) :
    E7.coord a (cofr I p w) = covAlt I p a ![w] := by
  unfold cofr covMap
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, E7.coord_ofFun]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;> simp [covAlt, altToCov_apply]

theorem pullAlt_cofr_e1s (I : ConstructionInput) (p : BulkCover I.D) (a : Fin 7) :
    pullAlt (cofr I p) (e1s a) = covAlt I p a := by
  ext v
  rw [pullAlt_apply]
  have hv : v = ![v 0] := by ext i; fin_cases i <;> rfl
  have h1 : (fun i : Fin 1 => (cofr I p) (v i)) = ![cofr I p (v 0)] := by ext i; fin_cases i; rfl
  rw [h1, bt_e1s_ev]
  simp only [Matrix.cons_val_zero]
  rw [coord_cofr, ← hv]

theorem bt_pullAlt_add {k : ℕ} (B : E7 →L[ℝ] E7) (x y : Alt k) :
    pullAlt B (x + y) = pullAlt B x + pullAlt B y := by ext v; rfl

theorem bt_pullAlt_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (x : Alt k) :
    pullAlt B (c • x) = c • pullAlt B x := by ext v; rfl

theorem bt_pullAlt_neg {k : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) :
    pullAlt B (-x) = -pullAlt B x := by ext v; rfl

theorem bt_pullAlt_sub {k : ℕ} (B : E7 →L[ℝ] E7) (x y : Alt k) :
    pullAlt B (x - y) = pullAlt B x - pullAlt B y := by ext v; rfl

theorem bt_pullAlt_sum {k : ℕ} (B : E7 →L[ℝ] E7) (f : Fin 4 → Alt k) :
    pullAlt B (∑ F, f F) = ∑ F, pullAlt B (f F) := by
  ext v; simp [pullAlt_apply, ContinuousAlternatingMap.sum_apply]

theorem bt_pullAlt_wedge {k l : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) (y : Alt l) :
    pullAlt B (ContinuousAlternatingMap.wedge x y : Alt (k + l)) =
      ContinuousAlternatingMap.wedge (pullAlt B x) (pullAlt B y) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap B x y).symm

/-- (proof of `bt_cofr_iso`, placed here so that later helper files can use it) -/
theorem bt_cofr_iso_aux (I : ConstructionInput) (p : BulkCover I.D) :
    ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = cofr I p := by
  have hinj : Function.Injective (cofr I p : E7 →ₗ[ℝ] E7) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : cofr I p v = 0 := hv
    have hc : ∀ a, covAlt I p a ![v] = 0 := fun a => by
      rw [← coord_cofr, hv']; simp
    refine bt_ker_dproj I.D p.1 v ?_ ?_
    · refine bt_etaLin_inj (bulkProj I.D p) _ (fun i => ?_)
      have h1 := hc i.succ
      have h2 : covAlt I p i.succ ![v] = eC i p ![v] := rfl
      rw [h2, bt_eC_apply] at h1
      have hpos : (![I.P.LT, I.P.L2, I.P.L3, I.P.L2, I.P.L3, I.P.LT] i) ≠ 0 := by
        have := I.P.LT_pos
        have := I.P.L2_pos
        have := I.P.L3_pos
        fin_cases i <;> simp <;> positivity
      exact (mul_eq_zero.1 h1).resolve_left hpos
    · have h1 := hc 0
      have h2 : covAlt I p 0 ![v] = Existence.atPoint (thetaCover I.D).val p ![v] := rfl
      rw [h2, bt_theta_apply] at h1
      exact h1
  have hsurj : Function.Surjective (cofr I p : E7 →ₗ[ℝ] E7) := LinearMap.injective_iff_surjective.1 hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (cofr I p) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), rfl⟩

end BulkTorsion
end Approx
end EinsteinSmallDiameter
