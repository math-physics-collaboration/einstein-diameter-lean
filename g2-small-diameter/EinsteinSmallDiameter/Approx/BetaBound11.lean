import EinsteinSmallDiameter.Approx.BetaBound10
import EinsteinSmallDiameter.Approx.CFBoundAux9

/-!
# `bt_beta_bound`, part 11: derivative bounds of `H^ch` and of its `z`-primitives `A, B`

`hCh_iter_bound`: `‖D^k H^ch(Z)‖ ≤ C ε L_T^{-k} e^{-πρ_Z/L_T}` for `ρ_Z ≥ L_T/2`, `k ≤ 6`.
`PerZ_hCh`: `H^ch` is `2L_T`-periodic in `z`, smooth off the axis, with zero period mean.
`aInt_iter_bound`: the same bound (constant `27C`) for `aInt P (e_i) = Ipr (∂_i H^ch)`, orders `≤ 2`, `i = x⁴, x⁵`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CE Assembly.Potentials

theorem PerZ_hCh (P : Params) : PerZ (hCh P) (2 * P.LT) := by
  refine ⟨fun Z hZ => (contDiffAt_hCh P hZ).contDiffWithinAt, fun Z => ?_, fun x y hxy => hCh_mean_zero P hxy⟩
  have e : Z + (2 * P.LT) • ev3 2 = mk3 (1 * Z 0) (1 * Z 1) (1 * Z 2 + 2 * ((1 : ℤ) : ℝ) * P.LT) := by
    ext j; fin_cases j <;> simp [mk3, ev3] <;> ring
  rw [e, hCh_id P (fun _ => 1) (fun _ => Or.inl rfl) 1]
  congr 1
  ext j; fin_cases j <;> simp [mk3]

theorem hCh_iter_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (Z : E3a), P.LT / 2 ≤ rhoAx Z → ∀ k ≤ 6,
    ‖iteratedFDeriv ℝ k (hCh P) Z‖ ≤
      C * Scales.ε P * (1 / P.LT) ^ k * Real.exp (-Real.pi * rhoAx Z / P.LT) := by
  obtain ⟨Co, hdec⟩ := arrayPot_osc_decay
  have hCo0 : 0 ≤ Co := by
    have := (norm_nonneg _).trans (hdec 0 (by norm_num) (mk3 1 0 0) (by simp [rhoAx, mk3]; norm_num))
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨Co, hCo0, fun P Z hZ k hk => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  let M : E3a →L[ℝ] E3a := κ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0.le (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hκ0]
  have hMZ : M Z = κ • Z := by simp [M]
  have hρ : rhoAx (κ • Z) = κ * rhoAx Z := fcC_rho_smul κ hκ0.le Z
  have hρ1 : 1 / 2 ≤ rhoAx (κ • Z) := by
    rw [hρ, hκ]; rw [show 1 / P.LT * rhoAx Z = rhoAx Z / P.LT by ring, le_div_iff₀ hLT]; linarith
  have hρ0 : 0 < rhoAx (κ • Z) := by linarith
  have hU : IsOpen {W : E3a | 0 < rhoAx W} := by
    have : Continuous rhoAx := by unfold rhoAx; fun_prop
    exact isOpen_lt continuous_const this
  have hcdU : ContDiffOn ℝ ∞ osc {W : E3a | 0 < rhoAx W} := fun W hW =>
    (contDiffAt_osc W hW).contDiffWithinAt
  have hcdZ : ContDiffAt ℝ ∞ osc (M Z) := by rw [hMZ]; exact hcdU.contDiffAt (hU.mem_nhds hρ0)
  have hcomp : ContDiffAt ℝ k (osc ∘ M) Z :=
    (hcdZ.comp Z M.contDiff.contDiffAt).of_le (by exact_mod_cast le_top)
  have e : hCh P = Scales.ε P • (osc ∘ M) := by
    funext X'; simp [hCh, M, hκ]
  rw [e, iteratedFDeriv_const_smul_apply hcomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
  have h1 := cfb_iter_comp_right osc {W : E3a | 0 < rhoAx W} hU hcdU M Z (by rw [hMZ]; exact hρ0) k
  rw [hMZ] at h1
  have h2 := hdec k hk (κ • Z) hρ1
  have h2' : ‖iteratedFDeriv ℝ k osc (κ • Z)‖ ≤ Co * Real.exp (-Real.pi * rhoAx (κ • Z)) := h2
  have h3 : ‖iteratedFDeriv ℝ k (osc ∘ M) Z‖ ≤ Co * Real.exp (-Real.pi * rhoAx (κ • Z)) * κ ^ k :=
    h1.trans (mul_le_mul h2' (pow_le_pow_left₀ (norm_nonneg _) hM k) (by positivity)
      (mul_nonneg hCo0 (Real.exp_pos _).le))
  have e2 : Real.exp (-Real.pi * rhoAx (κ • Z)) = Real.exp (-Real.pi * rhoAx Z / P.LT) := by
    rw [hρ, hκ]; congr 1; field_simp
  rw [e2] at h3
  calc Scales.ε P * ‖iteratedFDeriv ℝ k (osc ∘ M) Z‖ ≤ Scales.ε P * (Co * Real.exp (-Real.pi * rhoAx Z / P.LT) * κ ^ k) :=
        mul_le_mul_of_nonneg_left h3 hε
    _ = _ := by ring

/-- `‖D^j(∂_v H^ch)‖ ≤ ‖v‖ ‖D^{j+1}H^ch‖`. -/
theorem iter_fderiv_apply_le (f : E3a → ℝ) (hf : ContDiffAt ℝ ∞ (fderiv ℝ f) Z) (v : E3a) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun Z' => fderiv ℝ f Z' v) Z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) f Z‖ := by
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := v) hf (n := j) (N := ∞) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h1
  exact h1

theorem aInt_iter_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (Y : E3a), P.LT / 2 ≤ rhoAx Y →
    ∀ i : Fin 3, i ≠ 2 → ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (aInt P (ev3 i)) Y‖ ≤
      C * Scales.ε P * (1 / P.LT) ^ j * Real.exp (-Real.pi * rhoAx Y / P.LT) := by
  obtain ⟨C, hC0, hC⟩ := hCh_iter_bound
  refine ⟨27 * C, by positivity, fun P Y hY i hi j hj => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  set E : ℝ := Real.exp (-Real.pi * rhoAx Y / P.LT) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hρY : 0 < rhoAx Y := by linarith
  have hYax : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0 := by
    intro h; unfold rhoAx at hρY; rw [h, Real.sqrt_zero] at hρY; exact lt_irrefl _ hρY
  have hrho : ∀ t, rhoAx (mk3 (Y 0) (Y 1) t) = rhoAx Y := fun t => by simp [rhoAx, mk3]
  set g : E3a → ℝ := fun Z => fderiv ℝ (hCh P) Z (ev3 i) with hg
  have hgP : PerZ g (2 * P.LT) := (PerZ_hCh P).deriv i
  have hfd : ∀ Z : E3a, Z 0 ^ 2 + Z 1 ^ 2 ≠ 0 → ContDiffAt ℝ ∞ (fderiv ℝ (hCh P)) Z := fun Z hZ =>
    (contDiffAt_hCh P hZ).fderiv_right (m := ∞) (by simp)
  have hbk : ∀ k ≤ 2, ∀ t, ‖iteratedFDeriv ℝ k g (mk3 (Y 0) (Y 1) t)‖ ≤ C * Scales.ε P * κ ^ (k + 1) * E := by
    intro k hk t
    have hZax := axisFree_mk3 hYax t
    have h1 := iter_fderiv_apply_le (hCh P) (hfd _ hZax) (ev3 i) k
    rw [norm_ev3, one_mul] at h1
    refine h1.trans ?_
    have := hC P (mk3 (Y 0) (Y 1) t) (by rw [hrho]; exact hY) (k + 1) (by omega)
    rwa [hrho] at this
  have hb := Ipr_iter_bound hgP (by positivity : 0 < 2 * P.LT) hYax _ _ _ (hbk 0 (by norm_num)) (hbk 1 (by norm_num))
    (hbk 2 le_rfl)
  have hLκ : P.LT * κ = 1 := by rw [hκ]; field_simp
  have hnn : 0 ≤ C * Scales.ε P * E := by positivity
  show ‖iteratedFDeriv ℝ j (Ipr g) Y‖ ≤ _
  interval_cases j
  · refine hb.1.trans ?_
    have : 2 * P.LT * (C * Scales.ε P * κ ^ (0 + 1) * E) = 2 * (C * Scales.ε P * E) := by
      have : P.LT * κ = 1 := hLκ
      calc 2 * P.LT * (C * Scales.ε P * κ ^ (0 + 1) * E) = 2 * (P.LT * κ) * (C * Scales.ε P * E) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]; nlinarith
  · refine hb.2.1.trans ?_
    have : 3 * (C * Scales.ε P * κ ^ (0 + 1) * E + 2 * P.LT * (C * Scales.ε P * κ ^ (1 + 1) * E)) =
        9 * (C * Scales.ε P * E) * κ := by
      calc _ = 3 * (C * Scales.ε P * E) * κ * (1 + 2 * (P.LT * κ)) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]
    have : 0 ≤ C * Scales.ε P * E * κ := by positivity
    nlinarith
  · refine hb.2.2.trans ?_
    have : 9 * (C * Scales.ε P * κ ^ (1 + 1) * E + 2 * P.LT * (C * Scales.ε P * κ ^ (2 + 1) * E)) =
        27 * (C * Scales.ε P * E) * κ ^ 2 := by
      calc _ = 9 * (C * Scales.ε P * E) * κ ^ 2 * (1 + 2 * (P.LT * κ)) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]
    have : 0 ≤ C * Scales.ε P * E * κ ^ 2 := by positivity
    nlinarith

end EinsteinSmallDiameter.Approx.BulkTorsion
