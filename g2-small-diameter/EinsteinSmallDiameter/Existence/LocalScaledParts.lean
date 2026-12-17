import EinsteinSmallDiameter.Existence.LocalScaledDefs
import EinsteinSmallDiameter.Existence.ChartSystem

/-!
# Decomposition of `lem_localscaled` into smaller lemmas (part 4)

`lem_localscaled` is true but not a
single step. Its proof splits into:
1. `dt_chart_system` (P): in each chart, the rescaled readings of `(Pη, d(Θ'η), 𝔤*(𝖳η))` are a
   Dirac-type system `∑ⱼ Aⱼ∂ⱼu + Bu = F` in the rescaled reading `u` of `η`, with coefficients
   bounded in `C^{1,α}` (`A, K`) and `C^{0,α}` (`B`) by a constant depending only on `c₀, C₀, α`
   (uses `form_bound`, `metric_equiv`, `isCompact_admissible`, `chartReading_mextDeriv`,
   `Theta_pullAlt`, frame transport of `dTSymbol`/`dTFactor`, `|ρ(x)τ₀| ≤ |τ₀|L_b ≤ 1`);
2. `dirac_interior_estimate_scaled` (G): `dirac_interior_estimate` on a ball of radius `r ≤ 1`
   (rescaling `x ↦ x₀ + r x`, `holderENormOn_comp_smul`-type bookkeeping);
3. `localscaled_of_chart_estimates` (P, assembly): from the chart estimates on balls of radius
   `c₀/4` centred in `B_{c₀/2}` to the weighted inequality (`ℝ≥0∞` bookkeeping, `rho_compare` for the
   weights and the sup term, `formNorm`-vs-chart comparison via `metric_equiv`).
The theorem `lem_localscaled` of `LocalScaled.lean` is then the composition (this file does not
re-prove it, to avoid two copies).

Lemmas: `dt_chart_system`, `dirac_interior_estimate_scaled`. (Step 3 is the proof of
`lem_localscaled` itself, an assembly from these two and `dirac_interior_estimate`.)
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)
local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

theorem holderOnWith_of_dist_le' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ)) : HolderOnWith C α f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  have := h x hx y hy
  calc ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal (C * dist x y ^ (α : ℝ)) :=
        ENNReal.ofReal_le_ofReal this
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
      simp

theorem dist_le_of_holderOnWith' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith C α f s) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ) := by
  have := h x hx y hy
  rw [edist_dist, edist_dist] at this
  rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
    show (C : ℝ≥0∞) = ENNReal.ofReal C by simp, ← ENNReal.ofReal_mul (by positivity)] at this
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- affine rescale of a Hölder function, forward. -/
theorem holder_aff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {h : R7 → F}
    {L : ℝ≥0} {x₀ : R7} {r c M : ℝ} (hr : 0 < r) (hc : 0 ≤ c) {S T : Set R7}
    (hST : ∀ y ∈ S, x₀ + r • y ∈ T) (hh : HolderOnWith L α h T)
    (hM : c * L * r ^ (α : ℝ) ≤ M) :
    HolderOnWith M.toNNReal α (fun y => c • h (x₀ + r • y)) S := by
  refine holderOnWith_of_dist_le' fun y hy y' hy' => ?_
  have h1 := dist_le_of_holderOnWith' hh (hST y hy) (hST y' hy')
  have hd : dist (x₀ + r • y) (x₀ + r • y') = r * dist y y' := by
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]
  rw [hd, Real.mul_rpow hr.le dist_nonneg] at h1
  rw [dist_smul₀, Real.norm_of_nonneg hc]
  have hM0 : M.toNNReal = M ∨ True := Or.inr trivial
  have hMn : (M : ℝ) ≤ (M.toNNReal : ℝ) := Real.le_coe_toNNReal M
  calc c * dist (h (x₀ + r • y)) (h (x₀ + r • y')) ≤ c * (L * (r ^ (α:ℝ) * dist y y' ^ (α:ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = (c * L * r ^ (α:ℝ)) * dist y y' ^ (α:ℝ) := by ring
    _ ≤ M * dist y y' ^ (α:ℝ) := by gcongr
    _ ≤ _ := by gcongr

/-- backward: Hölder of the rescaled function gives Hölder of `h` on the image. -/
theorem holder_aff_back {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    {h : R7 → F} {L : ℝ≥0} {x₀ : R7} {r c M : ℝ} (hr : 0 < r) (hc : 0 < c) {S T : Set R7}
    (hTS : ∀ x ∈ T, (r⁻¹) • (x - x₀) ∈ S)
    (hh : HolderOnWith L α (fun y => c • h (x₀ + r • y)) S)
    (hM : c⁻¹ * L * (r⁻¹) ^ (α : ℝ) ≤ M) :
    HolderOnWith M.toNNReal α h T := by
  refine holderOnWith_of_dist_le' fun x hx x' hx' => ?_
  have h1 := dist_le_of_holderOnWith' hh (hTS x hx) (hTS x' hx')
  have e : ∀ z : R7, x₀ + r • (r⁻¹ • (z - x₀)) = z := fun z => by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  simp only [e] at h1
  have hd : dist (r⁻¹ • (x - x₀)) (r⁻¹ • (x' - x₀)) = r⁻¹ * dist x x' := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hr.le), dist_sub_right]
  rw [hd, Real.mul_rpow (inv_nonneg.2 hr.le) dist_nonneg, dist_smul₀, Real.norm_of_nonneg hc.le]
    at h1
  have h2 : dist (h x) (h x') ≤ c⁻¹ * (L * ((r⁻¹) ^ (α:ℝ) * dist x x' ^ (α:ℝ))) := by
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  have hMn : (M : ℝ) ≤ (M.toNNReal : ℝ) := Real.le_coe_toNNReal M
  calc dist (h x) (h x') ≤ _ := h2
    _ = (c⁻¹ * L * (r⁻¹) ^ (α:ℝ)) * dist x x' ^ (α:ℝ) := by ring
    _ ≤ M * dist x x' ^ (α:ℝ) := by gcongr
    _ ≤ _ := by gcongr

theorem fderiv_comp_aff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : R7 → F)
    (x₀ : R7) (r : ℝ) (y : R7) (hd : DifferentiableAt ℝ h (x₀ + r • y)) :
    fderiv ℝ (fun y => h (x₀ + r • y)) y = r • fderiv ℝ h (x₀ + r • y) := by
  have h1 : HasFDerivAt (fun y : R7 => x₀ + r • y) (r • ContinuousLinearMap.id ℝ R7) y :=
    ((hasFDerivAt_id y).const_smul r).const_add x₀
  have := hd.hasFDerivAt.comp y h1
  refine (this.fderiv : _).trans ?_
  ext v
  simp

theorem mem_ball_aff {x₀ : R7} {r s : ℝ} (hr : 0 < r) {y : R7} (hy : y ∈ ball (0 : R7) s) :
    x₀ + r • y ∈ ball x₀ (r * s) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  rw [mem_ball_zero_iff] at hy
  exact mul_lt_mul_of_pos_left hy hr

theorem mem_ball_aff_back {x₀ : R7} {r s : ℝ} (hr : 0 < r) {x : R7} (hx : x ∈ ball x₀ (r * s)) :
    r⁻¹ • (x - x₀) ∈ ball (0 : R7) s := by
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
  rw [mem_ball] at hx
  rw [inv_mul_lt_iff₀ hr]; exact hx

theorem aff_back_eq {x₀ : R7} {r : ℝ} (hr : 0 < r) (x : R7) : x₀ + r • (r⁻¹ • (x - x₀)) = x := by
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel

theorem norm_smul_clm_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (r : ℝ) (hr : 0 ≤ r) (L : E →L[ℝ] G) :
    ‖r • L‖ ≤ r * ‖L‖ := by
  have := ContinuousLinearMap.opNorm_smul_le r L
  rwa [Real.norm_of_nonneg hr] at this

set_option maxHeartbeats 800000 in
/-- **Lemma (scaled interior estimate).** `dirac_interior_estimate` on `ball x₀ r`, `0 < r ≤ 1`:
with the hypotheses of `dirac_interior_estimate` on `ball x₀ r` (derivative bounds of `A, K`
by `Lam/r`, Hölder constants of `DA, DK` by `Lam/r^{1+α}`, of `B` by `Lam/r^α`, `‖B‖ ≤ Lam/r` —
the scale-invariant normalisation), the conclusion holds on `ball x₀ (r/2)` with
`|Du| ≤ C(Mu/r + Mf + Kf r^α)` and `[Du]_α ≤ C(Mu r^{-1-α} + Mf r^{-α} + Kf)`.
Proof: apply `dirac_interior_estimate` to `ũ(y) = u(x₀ + r y)`, `Ã = A(x₀ + r·)`,
`B̃ = r B(x₀ + r·)`, `f̃ = r f(x₀ + r·)`; scaling of `fderiv` and of Hölder constants
(`HolderOnWith.comp`, the dilation `y ↦ x₀ + r y` is `r`-Lipschitz). -/
theorem dirac_interior_estimate_scaled {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {f : R7 → WR}
      {x₀ : R7} {r ρ' Mu Mf : ℝ} {Kf : ℝ≥0},
      0 < r → r ≤ 1 → r < ρ' → ContDiffOn ℝ 1 u (ball x₀ ρ') →
      (∀ j, ContDiffOn ℝ 1 (A j) (ball x₀ r)) → (∀ i, ContDiffOn ℝ 1 (K i) (ball x₀ r)) →
      (∀ x ∈ ball x₀ r, ∀ j, ‖A j x‖ ≤ Lam ∧ ‖K j x‖ ≤ Lam ∧
        r * ‖fderiv ℝ (A j) x‖ ≤ Lam ∧ r * ‖fderiv ℝ (K j) x‖ ≤ Lam) →
      (∀ j, HolderOnWith (Lam / r ^ (1 + (α : ℝ))).toNNReal α (fderiv ℝ (A j)) (ball x₀ r)) →
      (∀ j, HolderOnWith (Lam / r ^ (1 + (α : ℝ))).toNNReal α (fderiv ℝ (K j)) (ball x₀ r)) →
      (∀ x ∈ ball x₀ r, ∀ i j, (K i x).comp (A j x) + (K j x).comp (A i x) =
        (2 * g x i j) • ContinuousLinearMap.id ℝ VN) →
      (∀ x ∈ ball x₀ r, ∀ i j, g x i j = g x j i) →
      (∀ x ∈ ball x₀ r, ∀ ξ : Fin 7 → ℝ,
        lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, g x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2) →
      (∀ x ∈ ball x₀ r, r * ‖B x‖ ≤ Lam) →
      HolderOnWith (Lam / r ^ (1 + (α : ℝ))).toNNReal α B (ball x₀ r) →
      (∀ x ∈ ball x₀ r, ∑ j, A j x (pd u j x) + B x (u x) = f x) →
      (∀ x ∈ ball x₀ r, ‖u x‖ ≤ Mu) → (∀ x ∈ ball x₀ r, ‖f x‖ ≤ Mf) →
      HolderOnWith Kf α f (ball x₀ r) →
      (∀ x ∈ ball x₀ (r / 2), ‖fderiv ℝ u x‖ ≤ C * (Mu / r + Mf + Kf * r ^ (α : ℝ))) ∧
        HolderOnWith (C * (Mu * r ^ (-(1 + (α : ℝ))) + Mf * r ^ (-(α : ℝ)) + Kf)).toNNReal α
          (fderiv ℝ u) (ball x₀ (r / 2)) := by
  obtain ⟨C, hC0, hC⟩ := dirac_interior_estimate (N := N) (R := R) hα hα1 (lam := lam)
    (Lam := Lam) hlam
  refine ⟨C, hC0, ?_⟩
  intro A K g B u f x₀ r ρ' Mu Mf Kf hr hr1 hrρ hu hA hK hb hAh hKh hcl hsym hell hBb hBh heq
    hMu hMf hfh
  have hx0 : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hLam : 0 ≤ Lam := le_trans (norm_nonneg _) (hb x₀ hx0 0).1
  have hMu0 : 0 ≤ Mu := le_trans (norm_nonneg _) (hMu x₀ hx0)
  have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf x₀ hx0)
  have hrα : r ^ (1 + (α : ℝ)) = r * r ^ (α : ℝ) := by
    rw [Real.rpow_add hr, Real.rpow_one]
  have hrαpos : 0 < r ^ (α : ℝ) := Real.rpow_pos_of_pos hr _
  have hmem1 : ∀ y ∈ ball (0 : R7) 1, (x₀ + r • y) ∈ ball x₀ r := fun y hy => by
    have := mem_ball_aff (x₀ := x₀) hr hy
    rwa [mul_one] at this
  have hmemρ : ∀ y ∈ ball (0 : R7) (ρ' / r), (x₀ + r • y) ∈ ball x₀ ρ' := fun y hy => by
    have := mem_ball_aff (x₀ := x₀) hr hy
    rwa [mul_div_cancel₀ _ hr.ne'] at this
  have hφcd : ContDiff ℝ 1 (fun y : R7 => x₀ + r • y) := by fun_prop
  have hLamdiv : r * ((Lam / r ^ (1 + (α : ℝ))).toNNReal : ℝ) * r ^ (α : ℝ) ≤ Lam := by
    rw [Real.coe_toNNReal _ (by positivity), hrα]
    apply le_of_eq; field_simp
  have hdiffA : ∀ j, ∀ y ∈ ball (0 : R7) 1, DifferentiableAt ℝ (A j) ((x₀ + r • y)) := fun j y hy =>
    ((hA j).contDiffAt (isOpen_ball.mem_nhds (hmem1 y hy))).differentiableAt one_ne_zero
  have hdiffK : ∀ j, ∀ y ∈ ball (0 : R7) 1, DifferentiableAt ℝ (K j) ((x₀ + r • y)) := fun j y hy =>
    ((hK j).contDiffAt (isOpen_ball.mem_nhds (hmem1 y hy))).differentiableAt one_ne_zero
  have hdu : ∀ y ∈ ball (0 : R7) (ρ' / r), DifferentiableAt ℝ u ((x₀ + r • y)) := fun y hy =>
    (hu.contDiffAt (isOpen_ball.mem_nhds (hmemρ y hy))).differentiableAt one_ne_zero
  have hφ1 : ∀ y ∈ ball (0 : R7) 1, (x₀ + r • y) ∈ ball x₀ ρ' := fun y hy => by
    have := hmem1 y hy
    exact ball_subset_ball hrρ.le this
  have h1ρ : 1 < ρ' / r := (one_lt_div hr).2 hrρ
  have hball1ρ : ball (0 : R7) 1 ⊆ ball 0 (ρ' / r) := ball_subset_ball h1ρ.le
  have hhalf : ∀ y ∈ ball (0 : R7) (1 / 2), (x₀ + r • y) ∈ ball x₀ (r / 2) := fun y hy => by
    have := mem_ball_aff (x₀ := x₀) hr hy
    rwa [show r * (1 / 2) = r / 2 by ring] at this
  have hhalf1 : ball (0 : R7) (1 / 2) ⊆ ball 0 (ρ' / r) := fun y hy =>
    hball1ρ (ball_subset_ball (by norm_num) hy)
  have hfu : ∀ y ∈ ball (0 : R7) (ρ' / r),
      fderiv ℝ (fun y => u ((x₀ + r • y))) y = r • fderiv ℝ u ((x₀ + r • y)) := fun y hy =>
    fderiv_comp_aff u x₀ r y (hdu y hy)
  have hKf : ((r * Kf * r ^ (α : ℝ)).toNNReal : ℝ) = r * Kf * r ^ (α : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have key := @hC (fun j y => A j ((x₀ + r • y))) (fun j y => K j ((x₀ + r • y))) (fun y => g ((x₀ + r • y)))
    (fun y => r • B ((x₀ + r • y))) (fun y => u ((x₀ + r • y))) (fun y => r • f ((x₀ + r • y))) 0 (ρ' / r) Mu (r * Mf)
    (r * Kf * r ^ (α : ℝ)).toNNReal h1ρ
    (hu.comp (hφcd.contDiffOn) (fun y hy => hmemρ y hy))
    (fun j => (hA j).comp hφcd.contDiffOn (fun y hy => hmem1 y hy))
    (fun j => (hK j).comp hφcd.contDiffOn (fun y hy => hmem1 y hy))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · intro y hy j
    have hy' := hmem1 y hy
    obtain ⟨h1, h2, h3, h4⟩ := hb _ hy' j
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [fderiv_comp_aff _ x₀ r y (hdiffA j y hy)]
      exact (norm_smul_clm_le r hr.le _).trans h3
    · rw [fderiv_comp_aff _ x₀ r y (hdiffK j y hy)]
      exact (norm_smul_clm_le r hr.le _).trans h4
  · intro j
    have h := holder_aff (c := r) (M := Lam) hr hr.le (S := ball (0 : R7) 1) (T := ball x₀ r)
      hmem1 (hAh j) hLamdiv
    intro y hy y' hy'
    rw [fderiv_comp_aff _ x₀ r y (hdiffA j y hy), fderiv_comp_aff _ x₀ r y' (hdiffA j y' hy')]
    exact h y hy y' hy'
  · intro j
    have h := holder_aff (c := r) (M := Lam) hr hr.le (S := ball (0 : R7) 1) (T := ball x₀ r)
      hmem1 (hKh j) hLamdiv
    intro y hy y' hy'
    rw [fderiv_comp_aff _ x₀ r y (hdiffK j y hy), fderiv_comp_aff _ x₀ r y' (hdiffK j y' hy')]
    exact h y hy y' hy'
  · intro y hy i j; exact hcl _ (hmem1 y hy) i j
  · intro y hy i j; exact hsym _ (hmem1 y hy) i j
  · intro y hy ξ; exact hell _ (hmem1 y hy) ξ
  · intro y hy
    exact (norm_smul_clm_le r hr.le _).trans (hBb _ (hmem1 y hy))
  · exact holder_aff (c := r) (M := Lam) hr hr.le (S := ball (0 : R7) 1) (T := ball x₀ r)
      hmem1 hBh hLamdiv
  · intro y hy
    have e := heq _ (hmem1 y hy)
    simp only [pd] at e ⊢
    rw [hfu y (hball1ρ hy), ← e]
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_add, Finset.smul_sum]
  · intro y hy; exact hMu _ (hmem1 y hy)
  · intro y hy
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (hMf _ (hmem1 y hy)) hr.le
  · exact holder_aff (c := r) (M := r * Kf * r ^ (α : ℝ)) hr hr.le (S := ball (0 : R7) 1)
      (T := ball x₀ r) hmem1 hfh le_rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · have hy := mem_ball_aff_back (x₀ := x₀) (s := 1 / 2) hr
      (by rwa [show r * (1 / 2) = r / 2 by ring])
    have h := key.1 _ hy
    rw [hfu _ (hhalf1 hy), aff_back_eq hr x, hKf] at h
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h
    rw [show C * (Mu / r + Mf + Kf * r ^ (α : ℝ)) = (C * (Mu + r * Mf + r * Kf * r ^ (α : ℝ))) / r
      by field_simp, le_div_iff₀ hr]
    calc _ = r * ‖fderiv ℝ u x‖ := mul_comm _ _
      _ ≤ _ := h
  · have hh : HolderOnWith (C * (Mu + r * Mf + ↑(r * Kf * r ^ (α : ℝ)).toNNReal)).toNNReal α
        (fun y => r • fderiv ℝ u (x₀ + r • y)) (ball (0 : R7) (1 / 2)) := by
      intro y hy y' hy'
      have := key.2 y hy y' hy'
      rwa [hfu y (hhalf1 hy), hfu y' (hhalf1 hy')] at this
    refine holder_aff_back (S := ball (0 : R7) (1 / 2)) hr hr (fun x hx => ?_) hh ?_
    · exact mem_ball_aff_back (x₀ := x₀) (s := 1 / 2) hr
        (by rwa [show r * (1 / 2) = r / 2 by ring])
    · rw [Real.coe_toNNReal _ (by rw [hKf]; positivity), hKf]
      apply le_of_eq
      rw [Real.rpow_neg hr.le, Real.rpow_neg hr.le, Real.inv_rpow hr.le, hrα]
      field_simp

/-- **Lemma (chart expression of `𝒟_𝖳`), uniform in `δ`.** Same as `dt_chart_system` but with `Λ`
independent of the weight exponent `δ` (the quantifier `∀ δ` after `∃ Λ`); this is what
`lem_localscaled` needs (its constant must be uniform in `δ ∈ [-1,0]`). The statement of
`dt_chart_system` (with `Λ` depending on `δ`) is too weak for that and is a corollary. Truth: `Λ` does
not depend on `δ` because `δ` enters only through the factor `w_δ(x)⁻¹` which is on both sides of the
last conjunct (the weighted norms contain the same factor).
 Given `c₀ > 0, C₀, α` there is `Λ` such that for every
datum with `|τ₀|L_b ≤ 1`, scale atlas with these constants, `C¹` 3-form `η` and `x`, with
`u = cf(ρ(x)⁻³Φ_x^*η)` and `F` the 63 coordinates of the three rescaled readings of `Pη`, `d(Θ'η)`, `𝔤*(𝖳η)` (each with the
extra factor `ρ(x)` of the weighted norm `C^{0,α}_{δ;1}`), on `B_{c₀}`:
`∑ⱼ Aⱼ∂ⱼu + Bu = F` with `A, K, g` the frame transports of `dTSymbol`, `dTFactor` and the metric at
the reading of `φ` (exact factor), `‖A‖, ‖K‖, ‖DA‖, ‖DK‖, [DA]_α, [DK]_α, ‖B‖, [B]_α ≤ Λ`,
`Λ⁻¹|ξ|² ≤ ξᵀgξ ≤ Λ|ξ|²`. The precise normalisation of `F` is fixed by the first sentence; the
statement below records only what `localscaled_of_chart_estimates` uses: existence of the system and
the bounds, and that `F` is controlled by the three weighted `C^{0,α}` readings.
Derived from the shared chart layer
`Existence/ChartSystem.lean` (`chart_symbol_system`, `chartReading_dT_natural`), which also yields
`quasilinear_chart_system`. -/
theorem dt_chart_system' {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ (cf : Alt 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 35)),
    ∀ (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α), |D.τ₀| * D.Lb ≤ 1 →
    ∀ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3), TauCeti.IsSmoothForm 𝓘₇ 1 η → ∀ x : D.M, ∀ δ : ℝ,
    ∃ (Ah : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63)))
      (Kh : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 63) →L[ℝ] EuclideanSpace ℝ (Fin 35)))
      (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ)
      (Bh : R7 → (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63)))
      (F : R7 → EuclideanSpace ℝ (Fin 63)),
      let u : R7 → EuclideanSpace ℝ (Fin 35) :=
        fun q => cf ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from q))
      (∀ j, ContDiffOn ℝ 1 (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ 1 (Kh i) (ball 0 c₀)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ Λ ∧ ‖Kh j p‖ ≤ Λ ∧
        ‖fderiv ℝ (Ah j) p‖ ≤ Λ ∧ ‖fderiv ℝ (Kh j) p‖ ≤ Λ ∧ ‖Bh p‖ ≤ Λ) ∧
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Ah j)) (ball 0 c₀)) ∧
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Kh j)) (ball 0 c₀)) ∧
      HolderOnWith Λ.toNNReal α Bh (ball 0 c₀) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
        (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
        ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∑ j, Ah j p (pd u j p) + Bh p (u p) = F p) ∧
      ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) (fun q => F (show R7 from q)) ≤
        ENNReal.ofReal Λ * (A.weightedNorm 0 δ 1 (D.P η) + A.weightedNorm 0 δ 1 (D.dThetaPrime η) +
          A.weightedNorm 0 δ 1 (D.gaugeT η)) := by
  obtain ⟨Λ, hΛ, cf, cg, symA, -, hcg, H⟩ := model_linear_system (C₀ := C₀) hc₀ hα hα1
  refine ⟨Λ, hΛ, cf, ?_⟩
  intro D A hτL η hη x δ
  have hρ : 0 < D.ρ x :=
    lt_min (lt_max_of_lt_right D.gs_pos) (D.gs_pos.trans (D.gs_lt.trans D.LT_lt))
  have hρL : D.ρ x ≤ D.Lb := min_le_right _ _
  have hτ : |D.τ₀ * D.ρ x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left hρL (abs_nonneg _)).trans hτL
  have hC1 : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3)
      (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η q) p) (ball 0 c₀) :=
    ((chartReading_contDiff D A η hη x).const_smul ((D.ρ x)⁻¹ ^ 3)).contDiffOn
  obtain ⟨Ah, Kh, gh, Bh, -, hAs, hKs, hbd, hHA, hHK, hHB, hfac, hsym, hell, heq⟩ :=
    H (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
      (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η q) (D.τ₀ * D.ρ x)
      (scaledReading_phi_admissible D A x) hC1 hτ
  set R1 : E7 → Alt 4 := fun p => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) (D.P η) p with hR1
  set R2 : E7 → Alt 5 := fun p => (D.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (D.dThetaPrime η) p
    with hR2
  set R3 : E7 → Alt 1 := fun p => chartReading (A.chart x) (D.gaugeT η) p with hR3
  refine ⟨Ah, Kh, gh, Bh, fun p => cg (R1 (show E7 from p), R2 (show E7 from p), R3 (show E7 from p)),
    fun j => (hAs j).of_le (by simp), fun i => (hKs i).of_le (by simp), hbd, hHA, hHK, hHB,
    hfac, hsym, hell, fun p hp => ?_, ?_⟩
  · refine (heq p hp).trans ?_
    exact congrArg cg (chartReading_dT_natural D A η hη x p hp).symm
  · -- the weighted bookkeeping
    have hw : 0 < D.w δ x := Real.rpow_pos_of_pos (div_pos hρ (D.gs_pos.trans
      (D.gs_lt.trans D.LT_lt))) _
    have key : ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (R : E7 → Alt k),
        (∀ p, R p = D.ρ x • ((D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p)) →
        ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) R ≤
          A.weightedNorm 0 δ 1 u := by
      intro k u R hR
      have h1 : R = fun p => D.ρ x • ((D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p) := funext hR
      rw [h1, holderENormOn_zero_smul]
      refine le_trans (le_of_eq ?_) (le_iSup (fun x' => ENNReal.ofReal ((D.w δ x')⁻¹ *
        D.ρ x' ^ (1 : ℝ)) * holderENormOn 0 α (ball 0 c₀)
          (fun p => (D.ρ x')⁻¹ ^ k • chartReading (A.chart x') u p)) x)
      rw [Real.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hw.le), Real.enorm_of_nonneg hρ.le,
        mul_assoc]
    have e1 : ∀ p, R1 p = D.ρ x • ((D.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (D.P η) p) := by
      intro p; simp only [hR1, smul_smul]; congr 1; field_simp
    have e2 : ∀ p, R2 p = D.ρ x • ((D.ρ x)⁻¹ ^ 5 •
        chartReading (A.chart x) (D.dThetaPrime η) p) := by
      intro p; simp only [hR2, smul_smul]; congr 1; field_simp
    have e3 : ∀ p, R3 p = D.ρ x • ((D.ρ x)⁻¹ ^ 1 • chartReading (A.chart x) (D.gaugeT η) p) := by
      intro p; simp only [hR3, smul_smul]; rw [pow_one, mul_inv_cancel₀ hρ.ne', one_smul]
    have hF := holderENormOn_zero_clm_triple (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] EuclideanSpace ℝ (Fin 63)) α
      (ball 0 c₀) R1 R2 R3
    have hcgΛ : ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] EuclideanSpace ℝ (Fin 63))‖ₑ ≤ ENNReal.ofReal Λ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hcg
    calc ENNReal.ofReal ((D.w δ x)⁻¹) *
          holderENormOn 0 α (ball 0 c₀) (fun p => cg (R1 p, R2 p, R3 p))
        ≤ ENNReal.ofReal ((D.w δ x)⁻¹) * (ENNReal.ofReal Λ * (holderENormOn 0 α (ball 0 c₀) R1 +
            holderENormOn 0 α (ball 0 c₀) R2 + holderENormOn 0 α (ball 0 c₀) R3)) := by
          gcongr; exact hF.trans (by gcongr)
      _ = ENNReal.ofReal Λ * (ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) R1 +
            ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) R2 +
            ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) R3) := by ring
      _ ≤ _ := by
          gcongr
          · exact key _ R1 e1
          · exact key _ R2 e2
          · exact key _ R3 e3

/-- **Lemma (chart expression of `𝒟_𝖳`).** Given `c₀ > 0, C₀, α` there is `Λ` such that for every
datum with `|τ₀|L_b ≤ 1`, scale atlas with these constants, `C¹` 3-form `η` and `x`, with
`u = cf(ρ(x)⁻³Φ_x^*η)` and `F` the 63 coordinates of the three rescaled readings of `Pη`, `d(Θ'η)`, `𝔤*(𝖳η)` (each with the
extra factor `ρ(x)` of the weighted norm `C^{0,α}_{δ;1}`), on `B_{c₀}`:
`∑ⱼ Aⱼ∂ⱼu + Bu = F` with `A, K, g` the frame transports of `dTSymbol`, `dTFactor` and the metric at
the reading of `φ` (exact factor), `‖A‖, ‖K‖, ‖DA‖, ‖DK‖, [DA]_α, [DK]_α, ‖B‖, [B]_α ≤ Λ`,
`Λ⁻¹|ξ|² ≤ ξᵀgξ ≤ Λ|ξ|²`. The precise normalisation of `F` is fixed by the first sentence; the
statement below records only what `localscaled_of_chart_estimates` uses: existence of the system and
the bounds, and that `F` is controlled by the three weighted `C^{0,α}` readings. -/
theorem dt_chart_system {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (hα : 0 < α) (hα1 : α ≤ 1) (δ : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ (cf : Alt 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 35)),
    ∀ (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α), |D.τ₀| * D.Lb ≤ 1 →
    ∀ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3), TauCeti.IsSmoothForm 𝓘₇ 1 η → ∀ x : D.M,
    ∃ (Ah : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63)))
      (Kh : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 63) →L[ℝ] EuclideanSpace ℝ (Fin 35)))
      (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ)
      (Bh : R7 → (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63)))
      (F : R7 → EuclideanSpace ℝ (Fin 63)),
      let u : R7 → EuclideanSpace ℝ (Fin 35) :=
        fun q => cf ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from q))
      (∀ j, ContDiffOn ℝ 1 (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ 1 (Kh i) (ball 0 c₀)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ Λ ∧ ‖Kh j p‖ ≤ Λ ∧
        ‖fderiv ℝ (Ah j) p‖ ≤ Λ ∧ ‖fderiv ℝ (Kh j) p‖ ≤ Λ ∧ ‖Bh p‖ ≤ Λ) ∧
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Ah j)) (ball 0 c₀)) ∧
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Kh j)) (ball 0 c₀)) ∧
      HolderOnWith Λ.toNNReal α Bh (ball 0 c₀) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
        (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
        ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∑ j, Ah j p (pd u j p) + Bh p (u p) = F p) ∧
      ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) (fun q => F (show R7 from q)) ≤
        ENNReal.ofReal Λ * (A.weightedNorm 0 δ 1 (D.P η) + A.weightedNorm 0 δ 1 (D.dThetaPrime η) +
          A.weightedNorm 0 δ 1 (D.gaugeT η)) := by
  obtain ⟨Λ, hΛ, cf, h⟩ := dt_chart_system' (C₀ := C₀) (α := α) hc₀ hα hα1
  exact ⟨Λ, hΛ, cf, fun D A hτ η hη x => h D A hτ η hη x δ⟩

end Existence
end EinsteinSmallDiameter
