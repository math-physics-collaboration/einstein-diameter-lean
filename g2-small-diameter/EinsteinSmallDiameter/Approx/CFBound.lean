import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.Approx.CFBoundAux7
import EinsteinSmallDiameter.Approx.CFBoundAux9

/-!
# Frame-derivative bounds of `c_F = 1 + Σ_{F' ≠ F} h_{F'}` (lemma `bt_cF_bound'`)

`bt_cF_bound'` (the potentials lemma, (iii)): the statement used by the core
(`aCore_refReading`) and, via `CFBoundStmt_of'`, by the bulk (`bt_cF_bound`).
It only involves the planes of the families `F' ≠ F` (distance `≥ ρ`) and orders `≤ 3`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

variable {Is : ℕ → ConstructionInput}

/-- Statement of `bt_cF_bound'`. For every `ρ` with `L_T/64 ≤ ρ ≤ L_b` such that `y` has distance `≥ ρ` to every plane of
every family `F' ≠ F` (`rPlane`), the frame derivatives of order `≤ 3` of `c_F − 1` at `y` are at most
`C ε log(1/ε) ρ^{-|l|}`. The distance to the planes of `F` itself plays no role. -/
def CFBoundStmt' (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ (F : Fin 4) (ρ : ℝ) (y : H),
    (Is N).P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb (Is N).P →
    (∀ p : PlaneIdx, p.F ≠ famOf F → ρ ≤ rPlane (Is N).P.L2 (Is N).P.L3 (Is N).P.LT p y) →
    ∀ l : List (Fin 6), l.length ≤ 3 →
      ‖efdIter (Is N).P l (fun y ↦ cF (Is N).P (famOf F) y - 1) y‖ ≤
        C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * ρ⁻¹ ^ l.length

/-- Frame derivatives of `c_F − 1 = Σ_{F'≠F} h_{F'}` (pointwise form of `bt_cF_bound'`, any parameters with `L₂ = L₃`, `g_s` relation). -/
theorem cfb_cF_dbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (F : Fam) (y : H) (l : List (Fin 6)), l.length ≤ 3 →
    ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ p : PlaneIdx, p.F ≠ F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) →
    ‖efdIter P l (fun y ↦ cF P F y - 1) y‖ ≤ C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨C, hC0, hC⟩ := cfb_hF_dbound
  refine ⟨4 * C, by positivity, fun P h23 hgs' F y l hl ρ hρ hρLb hpl => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  classical
  set s : Finset Fam := ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F with hs
  have hcF : (fun y => cF P F y - 1) = fun y => ∑ F' ∈ s, hF P F' y := by
    funext y; simp [cF, hs]
  have hpl' : ∀ F' ∈ s, ∀ p : PlaneIdx, p.F = F' → ρ ≤ rPlane P.L2 P.L3 P.LT p y := by
    intro F' hF' p hp
    exact hpl p (by rw [hp]; exact (Finset.mem_erase.1 hF').1)
  have hex : ∀ F' : Fam, ∃ V : Set E6, IsOpen V ∧ (F' ∈ s → toE6 y ∈ V ∧
      ∀ w ∈ V, ContDiffAt ℝ ∞ (fun w : E6 => hF P F' (toE6.symm w)) w) := by
    intro F'
    by_cases h : F' ∈ s
    · obtain ⟨V, hVo, hzV, hVs⟩ := hF_openSmooth P h23 F' y ρ hρpos (hpl' F' h)
      exact ⟨V, hVo, fun _ => ⟨hzV, hVs⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun h' => absurd h' h⟩
  choose V hVo hV using hex
  set U : Set E6 := ⋂ F' ∈ s, V F' with hU
  have hUo : IsOpen U := isOpen_biInter_finset (fun F' _ => hVo F')
  have hzU : toE6 y ∈ U := by
    simp only [hU, Set.mem_iInter]
    exact fun F' hF' => (hV F' hF').1
  set g : Fam → E6 → ℝ := fun F' w => if F' ∈ s then hF P F' (toE6.symm w) else 0 with hg
  have hgs : ∀ i, ∀ z ∈ U, ContDiffAt ℝ ∞ (g i) z := by
    intro i z hz
    by_cases hi : i ∈ s
    · have : g i = fun w : E6 => hF P i (toE6.symm w) := by funext w; simp [hg, hi]
      rw [this]
      exact (hV i hi).2 z (by simp only [hU, Set.mem_iInter] at hz; exact hz i hi)
    · have : g i = fun _ => (0 : ℝ) := by funext w; simp [hg, hi]
      rw [this]; exact contDiffAt_const
  have hsum : (fun w : E6 => ∑ i ∈ s, g i w) = fun w => ∑ i ∈ s, hF P i (toE6.symm w) := by
    funext w; exact Finset.sum_congr rfl (fun i hi => by simp [hg, hi])
  rw [hcF, efdIter_eq_DIter']
  have hfun : (fun w : E6 => (fun y => ∑ F' ∈ s, hF P F' y) (toE6.symm w)) = fun w => ∑ i ∈ s, g i w := by
    rw [hsum]
  rw [hfun, DIter_sum P hUo s g hgs l (toE6 y) hzU]
  have hterm : ∀ i ∈ s, |DIter P l (g i) (toE6 y)| ≤
      C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
    intro i hi
    have : g i = fun w : E6 => hF P i (toE6.symm w) := by funext w; simp [hg, hi]
    rw [this, ← efdIter_eq_DIter']
    exact hC P h23 hgs' i y l hl ρ hρ hρLb (hpl' i hi)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≤ 4 := by
    have : s.card ≤ 4 := by
      calc s.card ≤ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).card := Finset.card_erase_le
        _ ≤ 4 := by decide
    exact_mod_cast this
  have hnn : 0 ≤ C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
    have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
    obtain ⟨hf1, -⟩ := eps_log_facts P h23 hgs'
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    exact mul_nonneg (mul_nonneg hC0 (mul_nonneg hε.le (by linarith))) (pow_nonneg (inv_nonneg.2 hρpos.le) _)
  calc (s.card : ℝ) * (C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length)
      ≤ 4 * (C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length) :=
        mul_le_mul_of_nonneg_right hcard hnn
    _ = _ := by ring

/-- **Lemma `bt_cF_bound'`.** See `CFBoundStmt'`. -/
theorem bt_cF_bound' (hI : FamilyScales Is) : CFBoundStmt' Is := by
  obtain ⟨C, hC0, hC⟩ := cfb_cF_dbound
  exact ⟨C, 0, fun N _ F ρ y hρ hρL hpl l hl =>
    hC (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N) (famOf F) y l hl ρ hρ hρL hpl⟩

theorem lb_ge_LT (P : Params) : P.LT ≤ Scales.Lb P := by
  unfold Scales.Lb
  apply Real.le_sqrt_of_sq_le
  nlinarith [P.L2_ge, P.L3_ge, P.LT_pos]

/-- `bt_cF_bound` (old form, `r ≥ L_T/64`, `|l| ≤ 2`) from `bt_cF_bound'` with `ρ = ϱ`. -/
theorem CFBoundStmt_of' (h : CFBoundStmt' Is) : CFBoundStmt Is := by
  obtain ⟨C, N₀, hC⟩ := h
  refine ⟨C, N₀, fun N hN y hy F l hl ↦ ?_⟩
  have hv : (Is N).P.LT / 64 ≤ varrho (Is N).P y := by
    unfold varrho
    refine le_min hy ?_
    have := lb_ge_LT (Is N).P
    linarith [(Is N).P.LT_pos]
  refine hC N hN F (varrho (Is N).P y) y hv (min_le_right _ _) (fun p _ ↦ ?_) l (by omega)
  exact (min_le_left _ _).trans (rmin_le_rPlane _ _ _ p y)

/-- Statement of `hF_grad_sharp` (the potentials lemma, (iii), `k = 1`, sharp form). `ρ` is any number with `0 < ρ ≤ L_b` and
`ρ ≤ r_P` for every plane `P` of the family `F` itself (so `ρ = ϱ_F = min{r_F, L_b}` is the best choice):
`|E_a h_F| ≤ C (g_s/ρ + ε) ρ⁻¹` for every frame index `a`, with `g_s = ε L_T`. No lower bound on `ρ`. -/
def HFGradSharpStmt (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ (F : Fin 4) (ρ : ℝ) (y : H),
    0 < ρ → ρ ≤ Scales.Lb (Is N).P →
    (∀ p : PlaneIdx, p.F = famOf F → ρ ≤ rPlane (Is N).P.L2 (Is N).P.L3 (Is N).P.LT p y) →
    ∀ a : Fin 6,
      ‖efd (Is N).P a (hFi (Is N).P F) y‖ ≤ C * ((Is N).P.gs / ρ + Scales.ε (Is N).P) * ρ⁻¹

/-- **Lemma `hF_grad_sharp`.** See `HFGradSharpStmt`. -/
theorem hF_grad_sharp (hI : FamilyScales Is) : HFGradSharpStmt Is := by
  obtain ⟨C, hC0, hC⟩ := cfb_hF_sharp
  refine ⟨C, 0, fun N _ F ρ y hρ hρL hpl a => ?_⟩
  have h := hC (Is N).P (hI.L2_eq_L3 N) (famOf F) y a ρ hρ hρL hpl
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_)
  unfold sharpB
  ring

end BulkTorsion
end Approx
end EinsteinSmallDiameter
