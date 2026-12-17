import EinsteinSmallDiameter.Existence.RegularityPert
import EinsteinSmallDiameter.Existence.RegularityStepAux

/-!
# Helpers for `dirac_step_lin`, part 2 (uniform bounds for difference quotients)

Applies the perturbed interior estimate `dirac_estimate_pert` to difference quotients.
See `RegularityStepAux.lean` for the Hölder/difference-quotient calculus.
-/

open Metric Set Filter
open scoped NNReal ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)

section
variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

/-- The conclusion of `dirac_estimate_pert` with its constants as parameters. -/
def PertEst (N R : ℕ) (α : ℝ≥0) (lam Lam ε₀ C : ℝ) : Prop :=
  ∀ {A E : Fin 7 → R7 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin R))}
      {K : Fin 7 → R7 → (EuclideanSpace ℝ (Fin R) →L[ℝ] EuclideanSpace ℝ (Fin N))}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ}
      {B : R7 → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin R))}
      {u : R7 → EuclideanSpace ℝ (Fin N)} {f : R7 → EuclideanSpace ℝ (Fin R)} {x₀ : R7}
      {ρ Mu Mf : ℝ} {Kf Ku : ℝ≥0},
      0 < ρ → DiracCoeff α lam Lam A K g B x₀ ρ →
      (∀ x ∈ ball x₀ ρ, ∀ j, ‖E j x‖ ≤ ε₀) →
      (∀ j, HolderOnWith (Lam * ρ ^ (-(α : ℝ))).toNNReal α (E j) (ball x₀ ρ)) →
      ContDiffOn ℝ 1 u (ball x₀ ρ) → HolderOnWith Ku α (fderiv ℝ u) (ball x₀ ρ) →
      (∀ x ∈ ball x₀ ρ, ∑ j, (A j x + E j x) (pd u j x) + B x (u x) = f x) →
      (∀ x ∈ ball x₀ ρ, ‖u x‖ ≤ Mu) → (∀ x ∈ ball x₀ ρ, ‖f x‖ ≤ Mf) →
      HolderOnWith Kf α f (ball x₀ ρ) →
      (∀ x ∈ ball x₀ (ρ / 2), ρ * ‖fderiv ℝ u x‖ ≤ C * (Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf)) ∧
      (∀ x ∈ ball x₀ (ρ / 2), ∀ x' ∈ ball x₀ (ρ / 2), ρ * ‖fderiv ℝ u x - fderiv ℝ u x'‖ ≤
        C * (Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf) * (dist x x' / ρ) ^ (α : ℝ))

theorem pertEst_exists {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (Lam : ℝ) (hlam : 0 < lam) :
    ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ PertEst N R α lam Lam ε₀ C :=
  dirac_estimate_pert (N := N) (R := R) hα hα1 (Lam := Lam) hlam



/-- Uniform `C^{1,α}` bounds for the difference quotients of a solution (application of the
perturbed interior estimate on `B(y, 2r)`). -/
theorem dq_uniform {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {lam Lam ε₀ Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : PertEst N R α lam Lam ε₀ Cp) {y : R7} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 8) {e : R7}
    (he : ‖e‖ ≤ 1) {A E : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
    {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {v : R7 → VN} {F : R7 → WR}
    {S H : ℝ≥0} (hcoef : DiracCoeff α lam Lam A K g B y (2 * r))
    (hEb : ∀ x ∈ ball y (2 * r), ∀ j, ‖E j x‖ ≤ ε₀)
    (hEH : ∀ j, HolderOnWith (Lam * (2 * r) ^ (-(α : ℝ))).toNNReal α (E j) (ball y (2 * r)))
    (hA : ∀ j, Nice α (A j) y (4 * r) S H) (hE : ∀ j, Nice α (E j) y (4 * r) S H)
    (hB : Nice α B y (4 * r) S H) (hF : Nice α F y (4 * r) S H) (hv : Nice α v y (4 * r) S H)
    (heq : ∀ x ∈ ball y (4 * r), ∑ j, (A j x + E j x) (pd v j x) + B x (v x) = F x) :
    ∃ C' : ℝ≥0, ∀ h : ℝ, 0 < h → h ≤ r →
      ContDiffOn ℝ 1 (dq e h v) (ball y r) ∧
      (∀ x ∈ ball y r, ‖dq e h v x‖ ≤ C' ∧ ‖fderiv ℝ (dq e h v) x‖ ≤ C') ∧
      HolderOnWith C' α (fderiv ℝ (dq e h v)) (ball y r) := by
  set MG : ℝ≥0 := S + 7 * (2 * S * S) + S * (‖v y‖₊ + S) with hMG
  set KG : ℝ≥0 := H + 7 * (2 * H * S + 2 * S * H) + (H * (‖v y‖₊ + S) + S * S) with hKG
  set M : ℝ := S + (2 * r) * MG + (2 * r) ^ ((1 : ℝ) + α) * KG with hM
  have hM0 : 0 ≤ M := by positivity
  have h2r : 0 < 2 * r := by linarith
  refine ⟨(S + Cp * M / (2 * r) + Cp * M / (2 * r) * (2 * r) ^ (-(α : ℝ))).toNNReal, fun h hh hhr => ?_⟩
  have hρ : (2 * r) + h ≤ 4 * r := by linarith
  have hsh : ∀ x ∈ ball y (2 * r), x + h • e ∈ ball y (4 * r) := fun x hx =>
    ball_shift he hh hρ hx ⟨hh.le, le_rfl⟩
  have hs : ball y (2 * r) ⊆ ball y (4 * r) := ball_subset_ball (by linarith)
  have hdv : ∀ x ∈ ball y (4 * r), DifferentiableAt ℝ v x := fun x hx =>
    (hv.1 x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hcd := dq_contDiffOn hα he hv hh hhr hr
  have hKu := dq_fderiv_holder he hv hh hhr hr
  obtain ⟨hG1, hG2⟩ := Gh_bounds hα1 hr hr1 he hA hE hB hF hv hh hhr
  have heq' : ∀ x ∈ ball y (2 * r), ∑ j, (A j x + E j x) (pd (dq e h v) j x) + B x (dq e h v x) =
      Gh e h A E B v F x := fun x hx =>
    dq_equation (hdv _ (hsh x hx)) (hdv x (hs hx)) (heq x (hs hx)) (heq _ (hsh x hx))
  obtain ⟨c1, c2⟩ := hP h2r hcoef hEb hEH hcd hKu heq'
    (fun x hx => hv.dq_norm_le he hh hρ hx) hG1 hG2
  have hr2 : 2 * r / 2 = r := by ring
  rw [hr2] at c1 c2
  have hsub : ball y r ⊆ ball y (2 * r) := ball_subset_ball (by linarith)
  have hD : ∀ x ∈ ball y r, ‖fderiv ℝ (dq e h v) x‖ ≤ Cp * M / (2 * r) := fun x hx => by
    rw [le_div_iff₀ h2r]; linarith [c1 x hx]
  have hcon : (0 : ℝ) ≤ (2 * r) ^ (-(α : ℝ)) := by positivity
  have hnn : 0 ≤ (S : ℝ) + Cp * M / (2 * r) + Cp * M / (2 * r) * (2 * r) ^ (-(α : ℝ)) := by positivity
  refine ⟨hcd.mono hsub, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · rw [Real.coe_toNNReal _ hnn]
    have := hv.dq_norm_le he hh hρ (hsub hx)
    have h3 : (0 : ℝ) ≤ Cp * M / (2 * r) := by positivity
    have h4 : (0 : ℝ) ≤ Cp * M / (2 * r) * (2 * r) ^ (-(α : ℝ)) := by positivity
    linarith
  · rw [Real.coe_toNNReal _ hnn]
    have := hD x hx
    have h3 : (0 : ℝ) ≤ (S : ℝ) := S.coe_nonneg
    have h4 : (0 : ℝ) ≤ Cp * M / (2 * r) * (2 * r) ^ (-(α : ℝ)) := by positivity
    linarith
  · refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ hnn]
    have h1 := c2 x hx z hz
    rw [Real.div_rpow dist_nonneg h2r.le] at h1
    have hd : 0 ≤ dist x z ^ (α : ℝ) := by positivity
    have e1 : ‖fderiv ℝ (dq e h v) x - fderiv ℝ (dq e h v) z‖ ≤
        Cp * M / (2 * r) * (2 * r) ^ (-(α : ℝ)) * dist x z ^ (α : ℝ) := by
      rw [Real.rpow_neg h2r.le]
      have : ‖fderiv ℝ (dq e h v) x - fderiv ℝ (dq e h v) z‖ * (2 * r) ≤
          Cp * M * (dist x z ^ (α : ℝ) / (2 * r) ^ (α : ℝ)) := by linarith
      rw [← le_div_iff₀ h2r] at this
      calc _ ≤ Cp * M * (dist x z ^ (α : ℝ) / (2 * r) ^ (α : ℝ)) / (2 * r) := this
        _ = _ := by field_simp
    have h3 : (0 : ℝ) ≤ (S : ℝ) := S.coe_nonneg
    have h5 : (0 : ℝ) ≤ Cp * M / (2 * r) := by positivity
    have h6 : (0 : ℝ) ≤ Cp * M / (2 * r) * (2 * r) ^ (-(α : ℝ)) := by positivity
    nlinarith [mul_nonneg h5 hd, mul_nonneg h3 hd]



theorem le_toNNReal_of {T : ℝ≥0} {ρ p Lam : ℝ} (hρ : 0 < ρ) (h : (T : ℝ) * ρ ^ p ≤ Lam) :
    T ≤ (Lam * ρ ^ (-p)).toNNReal := by
  have hp : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ p
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by
    have : 0 ≤ (T : ℝ) * ρ ^ p := by positivity
    have h0 : 0 ≤ Lam := this.trans h
    positivity)]
  rw [Real.rpow_neg hρ.le, ← div_eq_mul_inv, le_div_iff₀ hp]
  exact h

theorem hc_one_aux {lam Lam : ℝ} (hlam : 0 < lam) {U : Set R7} {g : R7 → Matrix (Fin 7) (Fin 7) ℝ}
    {y : R7} (hy : y ∈ U)
    (hell : ∀ x ∈ U, ∀ ξ : Fin 7 → ℝ,
    lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g x i j * ξ i * ξ j ∧
      ∑ i, ∑ j, g x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2) : 0 < Lam := by
  obtain ⟨h1, h2⟩ := hell y hy (Pi.single (0 : Fin 7) (1 : ℝ))
  have hs : ∑ i : Fin 7, ((Pi.single (0 : Fin 7) (1 : ℝ) : Fin 7 → ℝ) i) ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [hs] at h1 h2
  linarith

end
end Existence
end EinsteinSmallDiameter
