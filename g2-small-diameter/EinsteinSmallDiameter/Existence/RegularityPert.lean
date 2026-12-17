import EinsteinSmallDiameter.Existence.DiracSchauder

/-!
# Scaled and perturbed interior estimates for Dirac-type systems (regularity node, layer E)

* `DiracCoeff α lam Lam A K g B x₀ R`: the hypotheses of `dirac_interior_estimate` on the ball
  `B(x₀, R)`, written in SCALE-INVARIANT form (every quantity multiplied by the power of `R` that
  makes it dimensionless: `R‖DA‖ ≤ Lam`, `R^{1+α}[DA]_α ≤ Lam`, `R‖B‖ ≤ Lam`, `R^{1+α}[B]_α ≤ Lam`).
  It passes to sub-balls (`DiracCoeff.mono`).
* `dirac_estimate_scaled`: `dirac_interior_estimate` on `B(x₀, R)`, by rescaling to the unit ball.
* `dirac_estimate_pert`: the same for `∑ (Aⱼ + Eⱼ)∂ⱼu + Bu = f` with `‖Eⱼ‖ ≤ ε₀`,
  `R^α[Eⱼ]_α ≤ Lam`, where `ε₀ = ε₀(α, lam, Lam, N, R)`. The a-priori Hölder constant `Ku` of `Du`
  is a hypothesis but does not enter the conclusion.
-/

open Metric Set
open scoped NNReal ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)

variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

/-- The coefficient hypotheses of `dirac_interior_estimate` on `B(x₀, ρ)`, in scale-invariant form:
`A, K` are `C¹` with `‖A‖, ‖K‖ ≤ Lam`, `ρ‖DA‖, ρ‖DK‖ ≤ Lam`, `ρ^{1+α}[DA]_α, ρ^{1+α}[DK]_α ≤ Lam`;
exact Dirac factor `KᵢAⱼ + KⱼAᵢ = 2gᵢⱼ`, `g` symmetric with `lam ≤ g ≤ Lam`; `ρ‖B‖ ≤ Lam`,
`ρ^{1+α}[B]_α ≤ Lam`. -/
structure DiracCoeff (α : ℝ≥0) (lam Lam : ℝ) (A : Fin 7 → R7 → (VN →L[ℝ] WR))
    (K : Fin 7 → R7 → (WR →L[ℝ] VN)) (g : R7 → Matrix (Fin 7) (Fin 7) ℝ)
    (B : R7 → (VN →L[ℝ] WR)) (x₀ : R7) (ρ : ℝ) : Prop where
  cdA : ∀ j, ContDiffOn ℝ 1 (A j) (ball x₀ ρ)
  cdK : ∀ i, ContDiffOn ℝ 1 (K i) (ball x₀ ρ)
  bd : ∀ x ∈ ball x₀ ρ, ∀ j, ‖A j x‖ ≤ Lam ∧ ‖K j x‖ ≤ Lam ∧
    ρ * ‖fderiv ℝ (A j) x‖ ≤ Lam ∧ ρ * ‖fderiv ℝ (K j) x‖ ≤ Lam
  holA : ∀ j, HolderOnWith (Lam * ρ ^ (-(1 + (α : ℝ)))).toNNReal α (fderiv ℝ (A j)) (ball x₀ ρ)
  holK : ∀ j, HolderOnWith (Lam * ρ ^ (-(1 + (α : ℝ)))).toNNReal α (fderiv ℝ (K j)) (ball x₀ ρ)
  fac : ∀ x ∈ ball x₀ ρ, ∀ i j, (K i x).comp (A j x) + (K j x).comp (A i x) =
    (2 * g x i j) • ContinuousLinearMap.id ℝ VN
  symm : ∀ x ∈ ball x₀ ρ, ∀ i j, g x i j = g x j i
  ell : ∀ x ∈ ball x₀ ρ, ∀ ξ : Fin 7 → ℝ,
    lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g x i j * ξ i * ξ j ∧
      ∑ i, ∑ j, g x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2
  bdB : ∀ x ∈ ball x₀ ρ, ρ * ‖B x‖ ≤ Lam
  holB : HolderOnWith (Lam * ρ ^ (-(1 + (α : ℝ)))).toNNReal α B (ball x₀ ρ)

/-- **Lemma (sub-balls).** The scale-invariant hypotheses pass to every ball `B(y, σ) ⊆ B(x₀, ρ)`
with `0 < σ ≤ ρ`: `σ‖DA‖ ≤ ρ‖DA‖`, and `Lam ρ^{-1-α} ≤ Lam σ^{-1-α}` (`Lam ≥ 0` follows from
`‖A j x‖ ≤ Lam` when the ball is nonempty; the Hölder conditions are trivial on the empty set
otherwise — but `y ∈ B(x₀, ρ)` since `σ > 0`). Proof: `HolderOnWith.mono` + `mono_const`
with `Real.rpow_le_rpow_of_exponent_nonpos`/`Real.rpow_le_rpow_of_nonpos`; the other fields restrict. -/
theorem DiracCoeff.mono {α : ℝ≥0} {lam Lam : ℝ} {A : Fin 7 → R7 → (VN →L[ℝ] WR)}
    {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {g : R7 → Matrix (Fin 7) (Fin 7) ℝ}
    {B : R7 → (VN →L[ℝ] WR)} {x₀ y : R7} {ρ σ : ℝ}
    (h : DiracCoeff α lam Lam A K g B x₀ ρ) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hsub : ball y σ ⊆ ball x₀ ρ) : DiracCoeff α lam Lam A K g B y σ := by
  have hy : y ∈ ball x₀ ρ := hsub (mem_ball_self hσ)
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (h.bd y hy 0).1
  have hpow : ∀ a : ℝ, 0 ≤ a → Lam * ρ ^ (-a) ≤ Lam * σ ^ (-a) := fun a ha =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hσ hσρ (by linarith)) hLam
  have hH : ∀ a : ℝ, 0 ≤ a → (Lam * ρ ^ (-a)).toNNReal ≤ (Lam * σ ^ (-a)).toNNReal := fun a ha =>
    Real.toNNReal_le_toNNReal (hpow a ha)
  have h1 : (0 : ℝ) ≤ 1 + (α : ℝ) := by positivity
  refine ⟨fun j => (h.cdA j).mono hsub, fun i => (h.cdK i).mono hsub, fun x hx j => ?_,
    fun j => ((h.holA j).mono hsub).mono_const (hH _ h1),
    fun j => ((h.holK j).mono hsub).mono_const (hH _ h1),
    fun x hx => h.fac x (hsub hx), fun x hx => h.symm x (hsub hx), fun x hx => h.ell x (hsub hx),
    fun x hx => ?_, (h.holB.mono hsub).mono_const (hH _ h1)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.bd x (hsub hx) j
    refine ⟨a1, a2, le_trans ?_ a3, le_trans ?_ a4⟩
    · exact mul_le_mul_of_nonneg_right hσρ (ContinuousLinearMap.opNorm_nonneg _)
    · exact mul_le_mul_of_nonneg_right hσρ (ContinuousLinearMap.opNorm_nonneg _)
  · exact le_trans (mul_le_mul_of_nonneg_right hσρ (norm_nonneg _)) (h.bdB x (hsub hx))

/-! ### Rescaling helpers (`z ↦ x₀ + ρz`) -/

/-- Derivative of the affine map `z ↦ x₀ + ρz`. -/
theorem pert_hasFDerivAt_aff (x₀ : R7) (ρ : ℝ) (z : R7) :
    HasFDerivAt (fun z : R7 => x₀ + ρ • z) (ρ • ContinuousLinearMap.id ℝ R7) z :=
  ((hasFDerivAt_id z).const_smul ρ).const_add x₀

/-- `D(F(x₀ + ρ·))(z) = ρ DF(x₀ + ρz)`. -/
theorem pert_fderiv_aff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : R7 → G} (x₀ : R7)
    (ρ : ℝ) {z : R7} (hF : DifferentiableAt ℝ F (x₀ + ρ • z)) :
    fderiv ℝ (fun z => F (x₀ + ρ • z)) z = ρ • fderiv ℝ F (x₀ + ρ • z) := by
  have := (hF.hasFDerivAt.comp z (pert_hasFDerivAt_aff x₀ ρ z)).fderiv
  rw [show (fun z => F (x₀ + ρ • z)) = F ∘ (fun z : R7 => x₀ + ρ • z) from rfl, this]
  ext v; simp

/-- `∂ⱼ(F(x₀ + ρ·))(z) = ρ ∂ⱼF(x₀ + ρz)`. -/
theorem pert_pd_aff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : R7 → G} (x₀ : R7)
    (ρ : ℝ) {z : R7} (hF : DifferentiableAt ℝ F (x₀ + ρ • z)) (j : Fin 7) :
    pd (fun z => F (x₀ + ρ • z)) j z = ρ • pd F j (x₀ + ρ • z) := by
  unfold pd; rw [pert_fderiv_aff x₀ ρ hF]; simp

/-- `x₀ + ρ·B(0,r) ⊆ B(x₀, ρr)`. -/
theorem pert_aff_mem_ball {x₀ z : R7} {ρ r : ℝ} (hρ : 0 < ρ) (hz : z ∈ ball (0 : R7) r) :
    x₀ + ρ • z ∈ ball x₀ (ρ * r) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
  rw [mem_ball, dist_zero_right] at hz
  exact mul_lt_mul_of_pos_left hz hρ

/-- Hölder constant of `c·f(x₀ + ρ·)` on `B(0,r)`: `c ρ^α C`. -/
theorem pert_holder_aff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0} {f : R7 → G}
    {x₀ : R7} {ρ r c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) {C : ℝ≥0}
    (h : HolderOnWith C α f (ball x₀ (ρ * r))) :
    HolderOnWith (c * ρ ^ (α : ℝ) * C).toNNReal α (fun z => c • f (x₀ + ρ • z)) (ball 0 r) := by
  refine SchauderAux.holderOnWith_of_dist_le fun z hz z' hz' => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc]
  have h1 := h.dist_le (pert_aff_mem_ball hρ hz) (pert_aff_mem_ball hρ hz')
  have hd : dist (x₀ + ρ • z) (x₀ + ρ • z') = ρ * dist z z' := by
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hρ.le]
  rw [hd, Real.mul_rpow hρ.le dist_nonneg, dist_eq_norm] at h1
  calc c * ‖f (x₀ + ρ • z) - f (x₀ + ρ • z')‖
      ≤ c * (C * (ρ ^ (α : ℝ) * dist z z' ^ (α : ℝ))) := mul_le_mul_of_nonneg_left h1 hc
    _ = c * ρ ^ (α : ℝ) * C * dist z z' ^ (α : ℝ) := by ring

/-- `ρ·ρ^α·ρ^{-(1+α)} = 1`. -/
theorem pert_scale_id {α ρ : ℝ} (hρ : 0 < ρ) : ρ * ρ ^ α * ρ ^ (-(1 + α)) = 1 := by
  have h1 : ρ * ρ ^ α = ρ ^ (1 + α) := by rw [Real.rpow_add hρ, Real.rpow_one]
  rw [h1, Real.rpow_neg hρ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ _).ne']

/-- `ρ·ρ^α = ρ^{1+α}`. -/
theorem pert_mul_rpow_eq {α ρ : ℝ} (hρ : 0 < ρ) : ρ * ρ ^ α = ρ ^ (1 + α) := by
  rw [Real.rpow_add hρ, Real.rpow_one]

/-- `HolderOnWith` only depends on the values on the set. -/
theorem pert_holderOnWith_congr {G : Type*} [NormedAddCommGroup G] {α C : ℝ≥0} {f g : R7 → G}
    {s : Set R7} (h : HolderOnWith C α f s) (hfg : EqOn f g s) : HolderOnWith C α g s :=
  fun x hx y hy => by rw [← hfg hx, ← hfg hy]; exact h x hx y hy

/-- **Scaled interior estimate.** `dirac_interior_estimate` on a ball of radius `R`, in
scale-invariant form: with `M = Mu + R·Mf + R^{1+α}·Kf`,
`R‖Du‖ ≤ C·M` on `B(x₀, R/2)` and `R‖Du(x) - Du(x')‖ ≤ C·M·(|x - x'|/R)^α` there.
Proof: apply `dirac_interior_estimate` (constant `C` for `lam, Lam`) at `x₀ = 0`, `ρ' = 2`, to
`ũ(z) = u(x₀ + Rz)`, `Ã = A(x₀ + R·)`, `K̃ = K(x₀ + R·)`, `g̃ = g(x₀ + R·)`, `B̃ = R·B(x₀ + R·)`,
`f̃ = R·f(x₀ + R·)`; then `pd ũ j z = R • pd u j (x₀ + Rz)`, `Dũ(z) = R·Du(x₀+Rz)`,
`DÃ(z) = R·DA(x₀ + Rz)` (chain rule with the affine map `z ↦ x₀ + Rz`; `HasFDerivAt.comp`,
`fderiv_comp_add_left`/`fderiv_const_smul` style lemmas, or `HolderBall.dilationEquiv`), so
`‖DÃ‖ ≤ R‖DA‖ ≤ Lam`, `[DÃ]_α = R^{1+α}[DA]_α ≤ Lam`, `[B̃]_α = R^{1+α}[B]_α ≤ Lam`,
`Mũ = Mu`, `Mf̃ = R·Mf`, `Kf̃ = R^{1+α}·Kf`; Hölder constants of `F(x₀ + R·)` on `B(0,1)`:
`C·R^α` (`HolderOnWith.comp` with the Lipschitz map `z ↦ x₀ + Rz`, or by hand with
`SchauderAux.holderOnWith_of_dist_le`). Translate the conclusion back with `z = (x - x₀)/R`. -/
theorem dirac_estimate_scaled {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN}
      {f : R7 → WR} {x₀ : R7} {ρ Mu Mf : ℝ} {Kf : ℝ≥0},
      0 < ρ → DiracCoeff α lam Lam A K g B x₀ ρ → ContDiffOn ℝ 1 u (ball x₀ (2 * ρ)) →
      (∀ x ∈ ball x₀ ρ, ∑ j, A j x (pd u j x) + B x (u x) = f x) →
      (∀ x ∈ ball x₀ ρ, ‖u x‖ ≤ Mu) → (∀ x ∈ ball x₀ ρ, ‖f x‖ ≤ Mf) →
      HolderOnWith Kf α f (ball x₀ ρ) →
      (∀ x ∈ ball x₀ (ρ / 2), ρ * ‖fderiv ℝ u x‖ ≤ C * (Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf)) ∧
      (∀ x ∈ ball x₀ (ρ / 2), ∀ x' ∈ ball x₀ (ρ / 2), ρ * ‖fderiv ℝ u x - fderiv ℝ u x'‖ ≤
        C * (Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf) * (dist x x' / ρ) ^ (α : ℝ)) := by
  obtain ⟨C, hC, H⟩ := dirac_interior_estimate (N := N) (R := R) hα hα1 (Lam := Lam) hlam
  refine ⟨C, hC, ?_⟩
  intro A K g B u f x₀ ρ Mu Mf Kf hρ hD hu heq hMu hMf hKf
  have hx₀ : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (hD.bd x₀ hx₀ 0).1
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu x₀ hx₀)
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x₀ hx₀)
  have hmem : ∀ {z r}, z ∈ ball (0 : R7) r → (x₀ + ρ • z) ∈ ball x₀ (ρ * r) := fun hz => pert_aff_mem_ball hρ hz
  have hmem1 : ∀ {z}, z ∈ ball (0 : R7) 1 → (x₀ + ρ • z) ∈ ball x₀ ρ := fun hz => by
    simpa using hmem hz
  have hmem2 : ∀ {z}, z ∈ ball (0 : R7) 2 → (x₀ + ρ • z) ∈ ball x₀ (2 * ρ) := fun hz => by
    simpa [mul_comm] using hmem hz
  have haffc : ContDiff ℝ 1 (fun z : R7 => x₀ + ρ • z) := contDiff_const.add (contDiff_id.const_smul ρ)
  have hdA : ∀ j, ∀ z ∈ ball (0 : R7) 1, DifferentiableAt ℝ (A j) ((x₀ + ρ • z)) := fun j z hz =>
    ((hD.cdA j).differentiableOn one_ne_zero _ (hmem1 hz)).differentiableAt
      (isOpen_ball.mem_nhds (hmem1 hz))
  have hdK : ∀ j, ∀ z ∈ ball (0 : R7) 1, DifferentiableAt ℝ (K j) ((x₀ + ρ • z)) := fun j z hz =>
    ((hD.cdK j).differentiableOn one_ne_zero _ (hmem1 hz)).differentiableAt
      (isOpen_ball.mem_nhds (hmem1 hz))
  have hdu : ∀ z ∈ ball (0 : R7) 2, DifferentiableAt ℝ u ((x₀ + ρ • z)) := fun z hz =>
    (hu.differentiableOn one_ne_zero _ (hmem2 hz)).differentiableAt
      (isOpen_ball.mem_nhds (hmem2 hz))
  have hcst : ∀ (H : ℝ≥0), (H : ℝ) = Lam * ρ ^ (-(1 + (α : ℝ))) →
      (ρ * ρ ^ (α : ℝ) * H).toNNReal ≤ Lam.toNNReal := fun H hH => by
    refine Real.toNNReal_le_toNNReal (le_of_eq ?_)
    rw [hH, show ρ * ρ ^ (α : ℝ) * (Lam * ρ ^ (-(1 + (α : ℝ)))) =
      Lam * (ρ * ρ ^ (α : ℝ) * ρ ^ (-(1 + (α : ℝ)))) by ring, pert_scale_id hρ, mul_one]
  have hLamc : ((Lam * ρ ^ (-(1 + (α : ℝ)))).toNNReal : ℝ) = Lam * ρ ^ (-(1 + (α : ℝ))) :=
    Real.coe_toNNReal _ (by positivity)
  have hρ1 : ρ * 1 = ρ := mul_one ρ
  obtain ⟨h1, h2⟩ := @H (fun j z => A j ((x₀ + ρ • z))) (fun j z => K j ((x₀ + ρ • z))) (fun z => g ((x₀ + ρ • z)))
    (fun z => ρ • B ((x₀ + ρ • z))) (fun z => u ((x₀ + ρ • z))) (fun z => ρ • f ((x₀ + ρ • z))) 0 2 Mu (ρ * Mf)
    (ρ * ρ ^ (α : ℝ) * Kf).toNNReal (by norm_num)
    (hu.comp haffc.contDiffOn fun z hz => hmem2 hz)
    (fun j => (hD.cdA j).comp haffc.contDiffOn fun z hz => hmem1 hz)
    (fun j => (hD.cdK j).comp haffc.contDiffOn fun z hz => hmem1 hz)
    (fun z hz j => by
      obtain ⟨a1, a2, a3, a4⟩ := hD.bd ((x₀ + ρ • z)) (hmem1 hz) j
      refine ⟨a1, a2, ?_, ?_⟩
      · rw [pert_fderiv_aff x₀ ρ (hdA j z hz)]
        calc ‖ρ • fderiv ℝ (A j) (x₀ + ρ • z)‖ ≤ ‖ρ‖ * ‖fderiv ℝ (A j) (x₀ + ρ • z)‖ :=
              ContinuousLinearMap.opNorm_smul_le _ _
          _ = ρ * ‖fderiv ℝ (A j) (x₀ + ρ • z)‖ := by rw [Real.norm_of_nonneg hρ.le]
          _ ≤ Lam := a3
      · rw [pert_fderiv_aff x₀ ρ (hdK j z hz)]
        calc ‖ρ • fderiv ℝ (K j) (x₀ + ρ • z)‖ ≤ ‖ρ‖ * ‖fderiv ℝ (K j) (x₀ + ρ • z)‖ :=
              ContinuousLinearMap.opNorm_smul_le _ _
          _ = ρ * ‖fderiv ℝ (K j) (x₀ + ρ • z)‖ := by rw [Real.norm_of_nonneg hρ.le]
          _ ≤ Lam := a4)
    (fun j => by
      have := pert_holder_aff (r := 1) hρ hρ.le (by simpa only [hρ1] using hD.holA j)
      refine (pert_holderOnWith_congr this fun z hz => (pert_fderiv_aff x₀ ρ (hdA j z hz)).symm).mono_const
        (hcst _ hLamc))
    (fun j => by
      have := pert_holder_aff (r := 1) hρ hρ.le (by simpa only [hρ1] using hD.holK j)
      refine (pert_holderOnWith_congr this fun z hz => (pert_fderiv_aff x₀ ρ (hdK j z hz)).symm).mono_const
        (hcst _ hLamc))
    (fun z hz i j => hD.fac ((x₀ + ρ • z)) (hmem1 hz) i j)
    (fun z hz i j => hD.symm ((x₀ + ρ • z)) (hmem1 hz) i j)
    (fun z hz ξ => hD.ell ((x₀ + ρ • z)) (hmem1 hz) ξ)
    (fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]; exact hD.bdB ((x₀ + ρ • z)) (hmem1 hz))
    (by
      have := pert_holder_aff (r := 1) hρ hρ.le (by simpa only [hρ1] using hD.holB)
      exact this.mono_const (hcst _ hLamc))
    (fun z hz => by
      have hz2 : z ∈ ball (0 : R7) 2 := ball_subset_ball (by norm_num) hz
      simp only [pert_pd_aff x₀ ρ (hdu z hz2), map_smul, ContinuousLinearMap.smul_apply]
      rw [← Finset.smul_sum, ← smul_add, heq ((x₀ + ρ • z)) (hmem1 hz)])
    (fun z hz => hMu ((x₀ + ρ • z)) (hmem1 hz))
    (fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_le_mul_of_nonneg_left (hMf ((x₀ + ρ • z)) (hmem1 hz)) hρ.le)
    (by
      have := pert_holder_aff (r := 1) hρ hρ.le (by simpa only [hρ1] using hKf)
      exact this)
  have hKc : ((ρ * ρ ^ (α : ℝ) * Kf).toNNReal : ℝ) = ρ ^ (1 + (α : ℝ)) * Kf := by
    rw [Real.coe_toNNReal _ (by positivity), pert_mul_rpow_eq hρ]
  rw [hKc] at h1 h2
  set M := Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf with hM
  have hM0 : 0 ≤ M := by positivity
  have hinv : ∀ x : R7, (x₀ + ρ • (ρ⁻¹ • (x - x₀))) = x := fun x => by
    simp only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
  have hzb : ∀ x ∈ ball x₀ (ρ / 2), ρ⁻¹ • (x - x₀) ∈ ball (0 : R7) (1 / 2) := fun x hx => by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
      ← dist_eq_norm]
    rw [mem_ball] at hx
    rw [inv_mul_lt_iff₀ hρ]; linarith
  have hfd : ∀ x ∈ ball x₀ (ρ / 2), fderiv ℝ (fun z => u ((x₀ + ρ • z))) (ρ⁻¹ • (x - x₀)) =
      ρ • fderiv ℝ u x := fun x hx => by
    have hz2 : ρ⁻¹ • (x - x₀) ∈ ball (0 : R7) 2 := ball_subset_ball (by norm_num) (hzb x hx)
    have := pert_fderiv_aff x₀ ρ (hdu _ hz2)
    rw [hinv] at this
    exact this
  refine ⟨fun x hx => ?_, fun x hx x' hx' => ?_⟩
  · have := h1 _ (hzb x hx)
    rw [hfd x hx, norm_smul, Real.norm_of_nonneg hρ.le] at this
    exact this
  · have := (h2.dist_le (hzb x hx) (hzb x' hx'))
    rw [dist_eq_norm, hfd x hx, hfd x' hx',
      show ρ • fderiv ℝ u x - ρ • fderiv ℝ u x' = ρ • (fderiv ℝ u x - fderiv ℝ u x') from
        (smul_sub ρ _ _).symm, norm_smul, Real.norm_of_nonneg hρ.le,
      Real.coe_toNNReal _ (mul_nonneg hC hM0)] at this
    have hd : dist (ρ⁻¹ • (x - x₀)) (ρ⁻¹ • (x' - x₀)) = dist x x' / ρ := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), dist_sub_right, inv_mul_eq_div]
    rw [hd] at this
    exact this

/-- **Perturbed estimate at one point (stage of `dirac_estimate_pert`).** With `C₀` the constant of
`dirac_estimate_scaled`, `P ≥ sup d|Du|`, `T ≥ sup min(d,d')^{1+α}|Du(x)-Du(x')|/|x-x'|^α`
(`d(x) = ρ - |x - x₀|`), `κ ∈ (0, 1/4]` and `y ∈ B(x₀, ρ)`: the exact scaled estimate on
`B(y, κ d(y))` for `f - ∑ Eⱼ∂ⱼu` gives `κ d(y)|Du(y)| ≤ C₀ M̂` and the Hölder bound
`κd(y)|Du(y) - Du(x')| ≤ C₀ M̂ (|y-x'|/(κd(y)))^α` for `x' ∈ B(y, κd(y)/2)`, where
`M̂ = M + (14ε₀κ + 14Lamκ^{1+α})P + 28ε₀κ^{1+α}T`, `M = Mu + ρMf + ρ^{1+α}Kf`. -/
theorem pert_point {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {A E : Fin 7 → R7 → (VN →L[ℝ] WR)}
      {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {g : R7 → Matrix (Fin 7) (Fin 7) ℝ}
      {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {f : R7 → WR} {x₀ y : R7} {ρ Mu Mf : ℝ}
      {Kf : ℝ≥0} {ε₀ κ P T Mh : ℝ},
      0 < ρ → DiracCoeff α lam Lam A K g B x₀ ρ → 0 ≤ ε₀ →
      (∀ x ∈ ball x₀ ρ, ∀ j, ‖E j x‖ ≤ ε₀) →
      (∀ j, HolderOnWith (Lam * ρ ^ (-(α : ℝ))).toNNReal α (E j) (ball x₀ ρ)) →
      ContDiffOn ℝ 1 u (ball x₀ ρ) →
      (∀ x ∈ ball x₀ ρ, ∑ j, (A j x + E j x) (pd u j x) + B x (u x) = f x) →
      (∀ x ∈ ball x₀ ρ, ‖u x‖ ≤ Mu) → (∀ x ∈ ball x₀ ρ, ‖f x‖ ≤ Mf) →
      HolderOnWith Kf α f (ball x₀ ρ) → 0 < κ → κ ≤ 1 / 4 → 0 ≤ P → 0 ≤ T →
      (∀ x ∈ ball x₀ ρ, (ρ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ P) →
      (∀ x ∈ ball x₀ ρ, ∀ x' ∈ ball x₀ ρ,
        min (ρ - dist x x₀) (ρ - dist x' x₀) ^ (1 + (α : ℝ)) *
          (‖fderiv ℝ u x - fderiv ℝ u x'‖ / dist x x' ^ (α : ℝ)) ≤ T) →
      y ∈ ball x₀ ρ →
      Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf + (14 * ε₀ * κ + 14 * Lam * κ ^ (1 + (α : ℝ))) * P
        + 28 * ε₀ * κ ^ (1 + (α : ℝ)) * T ≤ Mh →
      κ * ((ρ - dist y x₀) * ‖fderiv ℝ u y‖) ≤ C₀ * Mh ∧
      ∀ x' ∈ ball y (κ * (ρ - dist y x₀) / 2),
        (κ * (ρ - dist y x₀)) * ‖fderiv ℝ u y - fderiv ℝ u x'‖ ≤
          C₀ * Mh * (dist y x' / (κ * (ρ - dist y x₀))) ^ (α : ℝ) := by
  obtain ⟨C, hC, H⟩ := dirac_estimate_scaled (N := N) (R := R) hα hα1 (Lam := Lam) hlam
  refine ⟨C, hC, ?_⟩
  intro A E K g B u f x₀ y ρ Mu Mf Kf ε₀ κ P T Mh hρ hD hε hEb hEh hu heq hMu hMf hKf hκ hκ4 hP hT
    hPb hTb hy hMh
  have hx₀ : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (hD.bd x₀ hx₀ 0).1
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu x₀ hx₀)
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x₀ hx₀)
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα
  have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  set d : ℝ := ρ - dist y x₀ with hd
  have hd0 : 0 < d := by have := mem_ball.1 hy; linarith
  have hdρ : d ≤ ρ := by have := dist_nonneg (x := y) (y := x₀); linarith
  set σ : ℝ := κ * d with hσ
  have hσ0 : 0 < σ := mul_pos hκ hd0
  have hσd : σ ≤ d / 4 := by rw [hσ]; nlinarith
  have hσρ : σ ≤ ρ := by linarith
  have hsub2 : ball y (2 * σ) ⊆ ball x₀ ρ := fun z hz => by
    rw [mem_ball] at hz ⊢
    have := dist_triangle z y x₀
    linarith
  have hsub1 : ball y σ ⊆ ball x₀ ρ := (ball_subset_ball (by linarith)).trans hsub2
  -- lower bound for d on the small ball
  have hdx : ∀ x ∈ ball y σ, 3 / 4 * d ≤ ρ - dist x x₀ := fun x hx => by
    rw [mem_ball] at hx
    have := dist_triangle x y x₀
    linarith
  -- bounds for Du
  set Dy : ℝ := 2 * P / d with hDy
  have hDy0 : 0 ≤ Dy := by positivity
  have hDu : ∀ x ∈ ball y σ, ‖fderiv ℝ u x‖ ≤ Dy := fun x hx => by
    have h1 := hPb x (hsub1 hx)
    have h2 := hdx x hx
    have h3 : 3 / 4 * d * ‖fderiv ℝ u x‖ ≤ P :=
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
    rw [hDy, le_div_iff₀ hd0]
    nlinarith [norm_nonneg (fderiv ℝ u x)]
  set Hh : ℝ := T / (d / 2) ^ (1 + (α : ℝ)) with hHh
  have hHh0 : 0 ≤ Hh := by positivity
  have hDuH : ∀ x ∈ ball y σ, ∀ x' ∈ ball y σ,
      ‖fderiv ℝ u x - fderiv ℝ u x'‖ ≤ Hh * dist x x' ^ (α : ℝ) := fun x hx x' hx' => by
    rcases eq_or_ne x x' with rfl | hne
    · simp; positivity
    have hdpos : 0 < dist x x' ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 hne) _
    have h1 := hTb x (hsub1 hx) x' (hsub1 hx')
    have h2 : d / 2 ≤ min (ρ - dist x x₀) (ρ - dist x' x₀) :=
      le_min (by linarith [hdx x hx]) (by linarith [hdx x' hx'])
    have h3 : (d / 2) ^ (1 + (α : ℝ)) ≤ min (ρ - dist x x₀) (ρ - dist x' x₀) ^ (1 + (α : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h2 (by positivity)
    have h4 : (d / 2) ^ (1 + (α : ℝ)) * (‖fderiv ℝ u x - fderiv ℝ u x'‖ / dist x x' ^ (α : ℝ)) ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) h1
    have hpos : 0 < (d / 2) ^ (1 + (α : ℝ)) := by positivity
    have h5 : ‖fderiv ℝ u x - fderiv ℝ u x'‖ / dist x x' ^ (α : ℝ) ≤ T / (d / 2) ^ (1 + (α : ℝ)) := by
      rw [le_div_iff₀ hpos]; linarith
    have h6 := (div_le_iff₀ hdpos).1 h5
    exact h6
  -- the perturbation term
  set Kt : ℝ := Kf + 7 * (ε₀ * Hh + Lam * ρ ^ (-(α : ℝ)) * Dy) with hKt
  have hKt0 : 0 ≤ Kt := by positivity
  have hfH : HolderOnWith Kt.toNNReal α (fun x => f x - ∑ j, E j x (pd u j x)) (ball y σ) := by
    refine SchauderAux.holderOnWith_of_dist_le fun x hx x' hx' => ?_
    rw [Real.coe_toNNReal _ hKt0]
    have hd' : 0 ≤ dist x x' ^ (α : ℝ) := by positivity
    have hf1 : ‖f x - f x'‖ ≤ Kf * dist x x' ^ (α : ℝ) := by
      have := hKf.dist_le (hsub1 hx) (hsub1 hx')
      rwa [dist_eq_norm] at this
    have hj : ∀ j, ‖E j x (pd u j x) - E j x' (pd u j x')‖ ≤
        (ε₀ * Hh + Lam * ρ ^ (-(α : ℝ)) * Dy) * dist x x' ^ (α : ℝ) := fun j => by
      have e1 : E j x (pd u j x) - E j x' (pd u j x') =
          E j x (pd u j x - pd u j x') + (E j x - E j x') (pd u j x') := by simp
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have a1 : ‖E j x (pd u j x - pd u j x')‖ ≤ ‖E j x‖ * ‖pd u j x - pd u j x'‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have a2 : ‖(E j x - E j x') (pd u j x')‖ ≤ ‖E j x - E j x'‖ * ‖pd u j x'‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have b1 : ‖E j x‖ ≤ ε₀ := hEb x (hsub1 hx) j
      have b2 : ‖pd u j x - pd u j x'‖ ≤ Hh * dist x x' ^ (α : ℝ) :=
        (norm_pd_sub_le u j x x').trans (hDuH x hx x' hx')
      have b3 : ‖E j x - E j x'‖ ≤ Lam * ρ ^ (-(α : ℝ)) * dist x x' ^ (α : ℝ) := by
        have := (hEh j).dist_le (hsub1 hx) (hsub1 hx')
        rwa [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at this
      have b4 : ‖pd u j x'‖ ≤ Dy := (norm_pd_le u j x').trans (hDu x' hx')
      have c1 : ‖E j x‖ * ‖pd u j x - pd u j x'‖ ≤ ε₀ * (Hh * dist x x' ^ (α : ℝ)) :=
        mul_le_mul b1 b2 (norm_nonneg _) hε
      have c2 : ‖E j x - E j x'‖ * ‖pd u j x'‖ ≤
          (Lam * ρ ^ (-(α : ℝ)) * dist x x' ^ (α : ℝ)) * Dy :=
        mul_le_mul b3 b4 (norm_nonneg _) (by positivity)
      nlinarith
    have hsum : ‖∑ j, E j x (pd u j x) - ∑ j, E j x' (pd u j x')‖ ≤
        7 * ((ε₀ * Hh + Lam * ρ ^ (-(α : ℝ)) * Dy) * dist x x' ^ (α : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
      simp
    have e2 : f x - ∑ j, E j x (pd u j x) - (f x' - ∑ j, E j x' (pd u j x')) =
        (f x - f x') - (∑ j, E j x (pd u j x) - ∑ j, E j x' (pd u j x')) := by abel
    rw [dist_eq_norm, e2]
    refine (norm_sub_le _ _).trans ?_
    rw [hKt]
    nlinarith
  have hfb : ∀ x ∈ ball y σ, ‖f x - ∑ j, E j x (pd u j x)‖ ≤ Mf + 7 * ε₀ * Dy := fun x hx => by
    refine (norm_sub_le _ _).trans ?_
    have h1 := hMf x (hsub1 hx)
    have h2 : ‖∑ j, E j x (pd u j x)‖ ≤ 7 * (ε₀ * Dy) := by
      have h7 : ∑ j : Fin 7, ε₀ * Dy = 7 * (ε₀ * Dy) := by simp
      rw [← h7]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (hEb x (hsub1 hx) j) ((norm_pd_le u j x).trans (hDu x hx)) (norm_nonneg _) hε
    nlinarith
  obtain ⟨h1, h2⟩ := @H A K g B u (fun x => f x - ∑ j, E j x (pd u j x)) y σ Mu (Mf + 7 * ε₀ * Dy)
    Kt.toNNReal hσ0 (hD.mono hσ0 hσρ hsub1) (hu.mono hsub2)
    (fun x hx => by
      have := heq x (hsub1 hx)
      simp only [add_apply, Finset.sum_add_distrib] at this
      rw [← this]; abel)
    (fun x hx => hMu x (hsub1 hx)) hfb hfH
  -- bound the scaled constant
  have hMq : Mu + σ * (Mf + 7 * ε₀ * Dy) + σ ^ (1 + (α : ℝ)) * (Kt.toNNReal : ℝ) ≤ Mh := by
    rw [Real.coe_toNNReal _ hKt0]
    refine le_trans ?_ hMh
    have s1 : σ ^ (1 + (α : ℝ)) ≤ ρ ^ (1 + (α : ℝ)) :=
      Real.rpow_le_rpow hσ0.le hσρ (by positivity)
    have s2 : σ * (7 * ε₀ * Dy) = 14 * ε₀ * κ * P := by
      rw [hσ, hDy]; field_simp; ring
    have hκp : σ ^ (1 + (α : ℝ)) = κ ^ (1 + (α : ℝ)) * d ^ (1 + (α : ℝ)) := by
      rw [hσ, Real.mul_rpow hκ.le hd0.le]
    have s3 : σ ^ (1 + (α : ℝ)) * (7 * (ε₀ * Hh)) ≤ 28 * ε₀ * κ ^ (1 + (α : ℝ)) * T := by
      have e1 : σ ^ (1 + (α : ℝ)) * Hh = (2 * κ) ^ (1 + (α : ℝ)) * T := by
        have e : σ ^ (1 + (α : ℝ)) * Hh = (σ ^ (1 + (α : ℝ)) / (d / 2) ^ (1 + (α : ℝ))) * T := by
          rw [hHh]; ring
        rw [e, ← Real.div_rpow (by positivity) (by positivity)]
        congr 2
        rw [hσ]; field_simp
      have e2 : (2 * κ) ^ (1 + (α : ℝ)) ≤ 4 * κ ^ (1 + (α : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hκ.le]
        have : (2 : ℝ) ^ (1 + (α : ℝ)) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        nlinarith [Real.rpow_nonneg hκ.le (1 + (α : ℝ))]
      calc σ ^ (1 + (α : ℝ)) * (7 * (ε₀ * Hh)) = 7 * ε₀ * (σ ^ (1 + (α : ℝ)) * Hh) := by ring
        _ ≤ 7 * ε₀ * (4 * κ ^ (1 + (α : ℝ)) * T) := by
          rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 hT) (by positivity)
        _ = 28 * ε₀ * κ ^ (1 + (α : ℝ)) * T := by ring
    have s4 : σ ^ (1 + (α : ℝ)) * (7 * (Lam * ρ ^ (-(α : ℝ)) * Dy)) ≤
        14 * Lam * κ ^ (1 + (α : ℝ)) * P := by
      have hdα : d ^ (α : ℝ) ≤ ρ ^ (α : ℝ) := Real.rpow_le_rpow hd0.le hdρ hα0.le
      have hds : d ^ (1 + (α : ℝ)) = d * d ^ (α : ℝ) := by rw [Real.rpow_add hd0, Real.rpow_one]
      have e : σ ^ (1 + (α : ℝ)) * (7 * (Lam * ρ ^ (-(α : ℝ)) * Dy)) =
          14 * Lam * κ ^ (1 + (α : ℝ)) * P * (d ^ (α : ℝ) / ρ ^ (α : ℝ)) := by
        rw [hκp, hds, Real.rpow_neg hρ.le, hDy]
        have : ρ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
        field_simp
        ring
      rw [e]
      have hle : d ^ (α : ℝ) / ρ ^ (α : ℝ) ≤ 1 := by
        rw [div_le_one (Real.rpow_pos_of_pos hρ _)]; exact hdα
      have : 0 ≤ 14 * Lam * κ ^ (1 + (α : ℝ)) * P := by positivity
      nlinarith
    have s5 : σ * Mf ≤ ρ * Mf := mul_le_mul_of_nonneg_right hσρ hMf0
    have s6 : σ ^ (1 + (α : ℝ)) * (Kf : ℝ) ≤ ρ ^ (1 + (α : ℝ)) * Kf :=
      mul_le_mul_of_nonneg_right s1 Kf.coe_nonneg
    rw [hKt]
    nlinarith
  have hCM : C * (Mu + σ * (Mf + 7 * ε₀ * Dy) + σ ^ (1 + (α : ℝ)) * (Kt.toNNReal : ℝ)) ≤ C * Mh :=
    mul_le_mul_of_nonneg_left hMq hC
  have hyh : y ∈ ball y (σ / 2) := mem_ball_self (by positivity)
  refine ⟨?_, fun x' hx' => ?_⟩
  · have := h1 y hyh
    calc κ * (d * ‖fderiv ℝ u y‖) = σ * ‖fderiv ℝ u y‖ := by rw [hσ]; ring
      _ ≤ _ := this.trans hCM
  · have := h2 y hyh x' hx'
    exact this.trans (mul_le_mul_of_nonneg_right hCM (by positivity))

/-- Two-variable absorption: `P ≤ aM + c₁P + c₂T`, `T ≤ bM + d₁P + d₂T` with `c₁ ≤ 3/8`, `d₂ ≤ 1/4`, `c₂d₁ ≤ 1/16` give explicit bounds on `T` and `P`. -/
theorem pert_absorb_PT {P T M a b c₁ c₂ d₁ d₂ : ℝ} (hP0 : 0 ≤ P) (hT0 : 0 ≤ T) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₂ : 0 ≤ c₂) (hd₁ : 0 ≤ d₁)
    (hP : P ≤ a * M + c₁ * P + c₂ * T) (hT : T ≤ b * M + d₁ * P + d₂ * T)
    (hc₁ : c₁ ≤ 3 / 8) (hd₂ : d₂ ≤ 1 / 4) (hcd : c₂ * d₁ ≤ 1 / 16) :
    T ≤ (8 / 3 * b + 64 / 15 * d₁ * a) * M ∧ P ≤ 8 / 5 * (a * M + c₂ * T) := by
  have h1 : P ≤ 8 / 5 * (a * M + c₂ * T) := by nlinarith
  have h2 : T ≤ 4 / 3 * (b * M + d₁ * P) := by nlinarith
  refine ⟨?_, h1⟩
  have h3 : d₁ * P ≤ d₁ * (8 / 5 * (a * M + c₂ * T)) := mul_le_mul_of_nonneg_left h1 hd₁
  have h4 : d₁ * c₂ * T ≤ 1 / 16 * T := by
    rw [mul_comm d₁ c₂]; exact mul_le_mul_of_nonneg_right hcd hT0
  nlinarith [mul_nonneg hd₁ ha, mul_nonneg (mul_nonneg hd₁ ha) hM]

/-- Far pairs (`|x-x'| ≥ κd/2`) in the weighted Hölder quotient are controlled by `P`: `d^{1+α}·n/δ^α ≤ 4P/κ^α` when `n ≤ 2P/d`. -/
theorem pert_pair_far {α d κ δ n P : ℝ} (hd : 0 < d) (hκ : 0 < κ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hδ : κ * d / 2 ≤ δ) (hnP : n ≤ 2 * P / d) (hP : 0 ≤ P) :
    d ^ (1 + α) * (n / δ ^ α) ≤ 4 * P / κ ^ α := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hδα : (κ * d / 2) ^ α ≤ δ ^ α := Real.rpow_le_rpow (by positivity) hδ hα0.le
  have hpos : 0 < (κ * d / 2) ^ α := by positivity
  have h1 : n / δ ^ α ≤ (2 * P / d) / (κ * d / 2) ^ α :=
    calc n / δ ^ α ≤ (2 * P / d) / δ ^ α := div_le_div_of_nonneg_right hnP (by positivity)
      _ ≤ (2 * P / d) / (κ * d / 2) ^ α := div_le_div_of_nonneg_left (by positivity) hpos hδα
  have hd1 : 0 < d ^ (1 + α) := by positivity
  have h2 : d ^ (1 + α) * ((2 * P / d) / (κ * d / 2) ^ α) = 2 * P * 2 ^ α / κ ^ α := by
    rw [Real.rpow_add hd, Real.rpow_one, Real.div_rpow (by positivity) (by norm_num),
      Real.mul_rpow hκ.le hd.le]
    have : d ^ α ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
    have : κ ^ α ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
    have : (2:ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp
  have h3 : (2 : ℝ) ^ α ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) hα1
    simpa using this
  calc d ^ (1 + α) * (n / δ ^ α) ≤ d ^ (1 + α) * ((2 * P / d) / (κ * d / 2) ^ α) :=
        mul_le_mul_of_nonneg_left h1 hd1.le
    _ = 2 * P * 2 ^ α / κ ^ α := h2
    _ ≤ 4 * P / κ ^ α := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith

/-- Near pairs in the weighted Hölder quotient: from `κd·n ≤ Q(δ/(κd))^α` get `d^{1+α}·n/δ^α ≤ Q/κ^{1+α}`. -/
theorem pert_pair_near {α d κ δ n Q : ℝ} (hd : 0 < d) (hκ : 0 < κ) (hα0 : 0 < α)
    (hδ : 0 < δ) (hQ : 0 ≤ Q) (h : (κ * d) * n ≤ Q * (δ / (κ * d)) ^ α) :
    d ^ (1 + α) * (n / δ ^ α) ≤ Q / κ ^ (1 + α) := by
  have hσ : 0 < κ * d := by positivity
  have hδα : 0 < δ ^ α := by positivity
  have hσα : 0 < (κ * d) ^ α := by positivity
  rw [Real.div_rpow hδ.le hσ.le] at h
  have h1 : n / δ ^ α ≤ Q / ((κ * d) * (κ * d) ^ α) := by
    rw [div_le_div_iff₀ hδα (by positivity)]
    have : (κ * d) * n * (κ * d) ^ α ≤ Q * δ ^ α := by
      have h' := h
      rw [mul_div_assoc', le_div_iff₀ hσα] at h'
      exact h'
    nlinarith
  have e : d ^ (1 + α) * (Q / ((κ * d) * (κ * d) ^ α)) = Q / κ ^ (1 + α) := by
    rw [Real.rpow_add hd, Real.rpow_one, Real.rpow_add hκ, Real.rpow_one,
      Real.mul_rpow hκ.le hd.le]
    have : d ^ α ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
    have : κ ^ α ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
    field_simp
  calc d ^ (1 + α) * (n / δ ^ α) ≤ d ^ (1 + α) * (Q / ((κ * d) * (κ * d) ^ α)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Q / κ ^ (1 + α) := e

/-- From `(ρ/2)^{1+α}·n/δ^α ≤ T` get `ρ n ≤ 4T(δ/ρ)^α`. -/
theorem pert_final_holder {α ρ T n δ : ℝ} (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ)
    (hT : 0 ≤ T)
    (h : (ρ / 2) ^ (1 + α) * (n / δ ^ α) ≤ T) :
    ρ * n ≤ 4 * T * (δ / ρ) ^ α := by
  have hδα : 0 < δ ^ α := by positivity
  have hq : 0 < (ρ / 2) ^ (1 + α) := by positivity
  have h1 : n ≤ T / (ρ / 2) ^ (1 + α) * δ ^ α := by
    rw [← div_le_iff₀ hδα, le_div_iff₀ hq]; linarith
  have e : ρ * (T / (ρ / 2) ^ (1 + α) * δ ^ α) = 2 ^ (1 + α) * T * (δ / ρ) ^ α := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.div_rpow hρ.le (by norm_num),
      Real.div_rpow hδ.le hρ.le, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    have : ρ ^ α ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    have : (2:ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp
  have h2 : (2 : ℝ) ^ (1 + α) ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show 1 + α ≤ 2 by linarith)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  calc ρ * n ≤ ρ * (T / (ρ / 2) ^ (1 + α) * δ ^ α) := mul_le_mul_of_nonneg_left h1 hρ.le
    _ = 2 ^ (1 + α) * T * (δ / ρ) ^ α := e
    _ ≤ 4 * T * (δ / ρ) ^ α := by
        have : 0 ≤ T * (δ / ρ) ^ α := by positivity
        nlinarith

set_option maxHeartbeats 800000 in
/-- **Lemma (perturbed interior estimate, weighted-sup absorption).** As `dirac_estimate_scaled`
for `∑ⱼ (Aⱼ + Eⱼ)∂ⱼu + Bu = f`, where `‖Eⱼ‖ ≤ ε₀` and `ρ^α[Eⱼ]_α ≤ Lam` on `B(x₀, ρ)`; `ε₀`
depends only on `α, lam, Lam` (and `N, R`). The a-priori constant `Ku` (`Du` is `α`-Hölder on the
ball) is only used to know that the quantities below are finite.

Proof. `C₀ :=` constant of `dirac_estimate_scaled`. For `y ∈ B := B(x₀, ρ)` let
`d(y) = ρ - |y - x₀|`. For `κ ∈ (0, 1/4]` put
`P := sup_{y∈B} d(y)|Du(y)|`, `T := sup_{y∈B} (κd(y))^{1+α}[Du]_{α, B(y, κd(y)/2)}`,
both finite (`|Du| ≤ |Du(x₀)| + Ku ρ^α`). At each `y` apply `dirac_estimate_scaled` on
`B(y, κd(y))` (`DiracCoeff.mono`; `u` is `C¹` on `B(y, 2κd(y)) ⊆ B`) with
`f̃ = f - ∑ⱼ Eⱼ ∂ⱼu`: `‖f̃‖ ≤ Mf + 7ε₀ sup_{B(y,κd)}|Du| ≤ Mf + 14ε₀P/d(y)` and
`[f̃]_α ≤ Kf + 7(ε₀[Du]_{α,B(y,κd)} + Lam ρ^{-α} sup|Du|)`. Pairs in `B(y, κd)` at distance
`< κd(z)/2`-scale are controlled by `T`, the others by `P` (`|Du(z)-Du(z')| ≤ 2 sup|Du|`), giving
`(κd)^{1+α}[Du]_{α,B(y,κd)} ≤ c₁T + c₂κP` with numerical `c₁, c₂`. Collecting, with
`M := Mu + ρMf + ρ^{1+α}Kf`:
`κP ≤ C₀M + C₀(14ε₀κ + 14Lam κ^{1+α})P + 7C₀ε₀(c₁T + c₂κP)` and
`T ≤ C₀M + C₀(14ε₀κ + 14Lam κ^{1+α})P + 7C₀ε₀(c₁T + c₂κP)`.
ORDER OF CHOICES: first `κ` with `14C₀Lam κ^α ≤ 1/8`; then `ε₀` with
`14C₀ε₀ + 7C₀ε₀c₂ ≤ 1/8` and `7C₀ε₀c₁ ≤ min(1/2, κ/8)`. Then (finiteness!) `P ≤ 4C₀M/κ`,
`T ≤ 4C₀M`, and on `B(x₀, ρ/2)` (`d ≥ ρ/2`): `ρ|Du| ≤ 2P`, Hölder from `T` (near pairs) and `P`
(far pairs). `C := C(C₀, κ)`. -/
theorem dirac_estimate_pert {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {A E : Fin 7 → R7 → (VN →L[ℝ] WR)}
      {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {g : R7 → Matrix (Fin 7) (Fin 7) ℝ}
      {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {f : R7 → WR} {x₀ : R7} {ρ Mu Mf : ℝ}
      {Kf Ku : ℝ≥0},
      0 < ρ → DiracCoeff α lam Lam A K g B x₀ ρ →
      (∀ x ∈ ball x₀ ρ, ∀ j, ‖E j x‖ ≤ ε₀) →
      (∀ j, HolderOnWith (Lam * ρ ^ (-(α : ℝ))).toNNReal α (E j) (ball x₀ ρ)) →
      ContDiffOn ℝ 1 u (ball x₀ ρ) → HolderOnWith Ku α (fderiv ℝ u) (ball x₀ ρ) →
      (∀ x ∈ ball x₀ ρ, ∑ j, (A j x + E j x) (pd u j x) + B x (u x) = f x) →
      (∀ x ∈ ball x₀ ρ, ‖u x‖ ≤ Mu) → (∀ x ∈ ball x₀ ρ, ‖f x‖ ≤ Mf) →
      HolderOnWith Kf α f (ball x₀ ρ) →
      (∀ x ∈ ball x₀ (ρ / 2), ρ * ‖fderiv ℝ u x‖ ≤ C * (Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf)) ∧
      (∀ x ∈ ball x₀ (ρ / 2), ∀ x' ∈ ball x₀ (ρ / 2), ρ * ‖fderiv ℝ u x - fderiv ℝ u x'‖ ≤
        C * (Mu + ρ * Mf + ρ ^ (1 + (α : ℝ)) * Kf) * (dist x x' / ρ) ^ (α : ℝ)) := by
  obtain ⟨C₁, hC₁, Hp⟩ := pert_point (N := N) (R := R) hα hα1 (Lam := Lam) hlam
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα
  have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  set C₀ : ℝ := C₁ + 1 with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  have hC₁₀ : C₁ ≤ C₀ := by linarith
  set L : ℝ := max Lam 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set η : ℝ := 1 / (56 * C₀ * L + 1) with hη
  have hη0 : 0 < η := by positivity
  set κ : ℝ := min (1 / 4) (η ^ ((α : ℝ)⁻¹)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (Real.rpow_pos_of_pos hη0 _)
  have hκ4 : κ ≤ 1 / 4 := min_le_left _ _
  set θ : ℝ := κ ^ (α : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hκ0 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hκ0.le (by linarith) hα0.le
  have hθη : θ ≤ η :=
    calc θ ≤ (η ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) := Real.rpow_le_rpow hκ0.le (min_le_right _ _) hα0.le
      _ = η := Real.rpow_inv_rpow hη0.le hα0.ne'
  have hLθ : 14 * C₀ * L * θ ≤ 1 / 4 := by
    have h1 : 56 * C₀ * L * η ≤ 1 := by
      rw [hη, mul_one_div, div_le_one (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left hθη (mul_nonneg hC₀.le hL0)
    linarith
  set G : ℝ := C₀ * (14 / θ + 14 * L) + 4 / θ with hG
  have hG0 : 0 < G := by positivity
  set ε₀ : ℝ := min 1 (min (1 / (112 * C₀)) (1 / (448 * C₀ * G))) with hε
  have hε0 : 0 < ε₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε₀ ≤ 1 := min_le_left _ _
  have hε2 : 112 * C₀ * ε₀ ≤ 1 := by
    have : ε₀ ≤ 1 / (112 * C₀) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hε3 : 448 * C₀ * G * ε₀ ≤ 1 := by
    have : ε₀ ≤ 1 / (448 * C₀ * G) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set a : ℝ := C₀ / κ with ha
  set b : ℝ := C₀ / (κ * θ) with hb
  set c₂ : ℝ := 28 * C₀ * ε₀ with hc₂
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set cT : ℝ := 8 / 3 * b + 64 / 15 * G * a with hcT
  set cP : ℝ := 8 / 5 * (a + c₂ * cT) with hcP
  have hcT0 : 0 ≤ cT := by positivity
  have hcP0 : 0 ≤ cP := by positivity
  refine ⟨ε₀, hε0, 2 * cP + 4 * cT, by positivity, ?_⟩
  intro A E K g B u f x₀ ρ Mu Mf Kf Ku hρ hD hEb hEh hu hKu heq hMu hMf hKf
  have hx₀ : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
  have hLam : 0 ≤ Lam := (norm_nonneg _).trans (hD.bd x₀ hx₀ 0).1
  have hLeq : L = Lam := max_eq_left hLam
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu x₀ hx₀)
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x₀ hx₀)
  set s : ℝ := 1 + (α : ℝ) with hs
  have hκs : κ ^ s = κ * θ := by rw [hs, Real.rpow_add hκ0, Real.rpow_one]
  set M : ℝ := Mu + ρ * Mf + ρ ^ s * Kf with hM
  have hM0 : 0 ≤ M := by positivity
  -- ratio bound from Hölder
  have hratio : ∀ x ∈ ball x₀ ρ, ∀ x' ∈ ball x₀ ρ,
      ‖fderiv ℝ u x - fderiv ℝ u x'‖ / dist x x' ^ (α : ℝ) ≤ Ku := fun x hx x' hx' => by
    rcases eq_or_ne x x' with rfl | hne
    · simp
    have hpos : 0 < dist x x' ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 hne) _
    rw [div_le_iff₀ hpos]
    have := hKu.dist_le hx hx'
    rwa [dist_eq_norm] at this
  have hdpos : ∀ x ∈ ball x₀ ρ, 0 < ρ - dist x x₀ := fun x hx => by
    have := mem_ball.1 hx; linarith
  have hdle : ∀ x, ρ - dist x x₀ ≤ ρ := fun x => by
    have := dist_nonneg (x := x) (y := x₀); linarith
  -- the two suprema
  have bddP : BddAbove (Set.range fun x : ball x₀ ρ => (ρ - dist x.1 x₀) * ‖fderiv ℝ u x.1‖) := by
    refine ⟨ρ * (‖fderiv ℝ u x₀‖ + Ku * ρ ^ (α : ℝ)), ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := hKu.dist_le x.2 hx₀
    rw [dist_eq_norm] at h1
    have h2 : dist x.1 x₀ ^ (α : ℝ) ≤ ρ ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (mem_ball.1 x.2).le hα0.le
    have h3 : ‖fderiv ℝ u x.1‖ ≤ ‖fderiv ℝ u x₀‖ + Ku * ρ ^ (α : ℝ) := by
      have := norm_le_insert' (fderiv ℝ u x.1) (fderiv ℝ u x₀)
      have h4 := mul_le_mul_of_nonneg_left h2 Ku.coe_nonneg
      linarith
    exact mul_le_mul (hdle _) h3 (norm_nonneg _) hρ.le
  have bddT : BddAbove (Set.range fun p : ball x₀ ρ × ball x₀ ρ =>
      min (ρ - dist p.1.1 x₀) (ρ - dist p.2.1 x₀) ^ s *
        (‖fderiv ℝ u p.1.1 - fderiv ℝ u p.2.1‖ / dist p.1.1 p.2.1 ^ (α : ℝ))) := by
    refine ⟨ρ ^ s * Ku, ?_⟩
    rintro _ ⟨⟨x, x'⟩, rfl⟩
    have hmin : min (ρ - dist x.1 x₀) (ρ - dist x'.1 x₀) ≤ ρ := (min_le_left _ _).trans (hdle _)
    have hmin0 : 0 ≤ min (ρ - dist x.1 x₀) (ρ - dist x'.1 x₀) :=
      le_min (hdpos _ x.2).le (hdpos _ x'.2).le
    exact mul_le_mul (Real.rpow_le_rpow hmin0 hmin (by positivity)) (hratio _ x.2 _ x'.2)
      (by positivity) (by positivity)
  set P : ℝ := ⨆ x : ball x₀ ρ, (ρ - dist x.1 x₀) * ‖fderiv ℝ u x.1‖ with hPdef
  set T : ℝ := ⨆ p : ball x₀ ρ × ball x₀ ρ,
      min (ρ - dist p.1.1 x₀) (ρ - dist p.2.1 x₀) ^ s *
        (‖fderiv ℝ u p.1.1 - fderiv ℝ u p.2.1‖ / dist p.1.1 p.2.1 ^ (α : ℝ)) with hTdef
  have hP0 : 0 ≤ P := Real.iSup_nonneg fun x => mul_nonneg (hdpos _ x.2).le (norm_nonneg _)
  have hT0 : 0 ≤ T := Real.iSup_nonneg fun p => by
    have := hratio _ p.1.2 _ p.2.2
    exact mul_nonneg (Real.rpow_nonneg (le_min (hdpos _ p.1.2).le (hdpos _ p.2.2).le) _)
      (by positivity)
  have hPb : ∀ x ∈ ball x₀ ρ, (ρ - dist x x₀) * ‖fderiv ℝ u x‖ ≤ P := fun x hx =>
    le_ciSup bddP ⟨x, hx⟩
  have hTb : ∀ x ∈ ball x₀ ρ, ∀ x' ∈ ball x₀ ρ,
      min (ρ - dist x x₀) (ρ - dist x' x₀) ^ s *
        (‖fderiv ℝ u x - fderiv ℝ u x'‖ / dist x x' ^ (α : ℝ)) ≤ T := fun x hx x' hx' =>
    le_ciSup bddT (⟨x, hx⟩, ⟨x', hx'⟩)
  set Mh : ℝ := M + (14 * ε₀ * κ + 14 * Lam * κ ^ s) * P + 28 * ε₀ * κ ^ s * T with hMh
  have hMh0 : 0 ≤ Mh := by positivity
  have hpt := fun y (hy : y ∈ ball x₀ ρ) =>
    @Hp A E K g B u f x₀ y ρ Mu Mf Kf ε₀ κ P T Mh hρ hD hε0.le hEb hEh hu heq hMu hMf hKf hκ0 hκ4
      hP0 hT0 hPb hTb hy le_rfl
  haveI : Nonempty (ball x₀ ρ) := ⟨⟨x₀, hx₀⟩⟩
  -- P-inequality
  have hPle : P ≤ C₀ * Mh / κ := by
    refine ciSup_le fun x => ?_
    obtain ⟨h1, -⟩ := hpt x.1 x.2
    rw [le_div_iff₀ hκ0]
    have := mul_le_mul_of_nonneg_right hC₁₀ hMh0
    linarith
  -- T-inequality: ordered pairs
  have key : ∀ x ∈ ball x₀ ρ, ∀ x' ∈ ball x₀ ρ, ρ - dist x x₀ ≤ ρ - dist x' x₀ →
      (ρ - dist x x₀) ^ s * (‖fderiv ℝ u x - fderiv ℝ u x'‖ / dist x x' ^ (α : ℝ)) ≤
        C₀ * Mh / (κ * θ) + 4 * P / θ := by
    intro x hx x' hx' hxx'
    have hd0 := hdpos x hx
    have hR0 : 0 ≤ C₀ * Mh / (κ * θ) := by positivity
    have hR1 : 0 ≤ 4 * P / θ := by positivity
    by_cases hxe : x = x'
    · subst hxe; simp; linarith
    have hδ : 0 < dist x x' := dist_pos.2 hxe
    by_cases hnear : dist x x' < κ * (ρ - dist x x₀) / 2
    · obtain ⟨-, h2⟩ := hpt x hx
      have h3 := h2 x' (mem_ball.2 (by rw [dist_comm]; exact hnear))
      have := pert_pair_near (α := (α : ℝ)) (d := ρ - dist x x₀) (κ := κ) (δ := dist x x')
        (n := ‖fderiv ℝ u x - fderiv ℝ u x'‖) (Q := C₁ * Mh) hd0 hκ0 hα0 hδ
        (by positivity) h3
      have h4 : C₁ * Mh / κ ^ s ≤ C₀ * Mh / (κ * θ) := by
        rw [hκs]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁₀ hMh0)
          (by positivity)
      linarith
    · have hnear := not_lt.1 hnear
      have hn1 : ‖fderiv ℝ u x‖ * (ρ - dist x x₀) ≤ P := by rw [mul_comm]; exact hPb x hx
      have hn2 : ‖fderiv ℝ u x'‖ * (ρ - dist x x₀) ≤ P :=
        (mul_le_mul_of_nonneg_left hxx' (norm_nonneg _)).trans (by rw [mul_comm]; exact hPb x' hx')
      have hn : ‖fderiv ℝ u x - fderiv ℝ u x'‖ ≤ 2 * P / (ρ - dist x x₀) := by
        rw [le_div_iff₀ hd0]
        have h5 := mul_le_mul_of_nonneg_right (norm_sub_le (fderiv ℝ u x) (fderiv ℝ u x')) hd0.le
        rw [add_mul] at h5
        linarith
      have := pert_pair_far (α := (α : ℝ)) (d := ρ - dist x x₀) (κ := κ) (δ := dist x x')
        (n := ‖fderiv ℝ u x - fderiv ℝ u x'‖) (P := P) hd0 hκ0 hα0 hαle hnear hn hP0
      linarith
  have hTle : T ≤ C₀ * Mh / (κ * θ) + 4 * P / θ := by
    refine ciSup_le fun p => ?_
    rcases le_total (ρ - dist p.1.1 x₀) (ρ - dist p.2.1 x₀) with h | h
    · rw [min_eq_left h]; exact key _ p.1.2 _ p.2.2 h
    · rw [min_eq_right h, dist_comm p.1.1 p.2.1, norm_sub_rev]; exact key _ p.2.2 _ p.1.2 h
  -- algebra
  have e1 : C₀ * Mh / κ = a * M + (14 * C₀ * ε₀ + 14 * C₀ * Lam * θ) * P + 28 * C₀ * ε₀ * θ * T := by
    rw [hMh, hκs, ha]; field_simp
  have e2 : C₀ * Mh / (κ * θ) + 4 * P / θ =
      b * M + (C₀ * (14 * ε₀ / θ + 14 * Lam) + 4 / θ) * P + 28 * C₀ * ε₀ * T := by
    rw [hMh, hκs, hb]; field_simp; ring
  have hLθ' : 14 * C₀ * Lam * θ ≤ 1 / 4 := by rw [← hLeq]; exact hLθ
  have hP2 : P ≤ a * M + 3 / 8 * P + c₂ * T := by
    have h1 : (14 * C₀ * ε₀ + 14 * C₀ * Lam * θ) ≤ 3 / 8 := by linarith
    have h2 : 28 * C₀ * ε₀ * θ * T ≤ c₂ * T := by
      rw [hc₂]
      have : 28 * C₀ * ε₀ * θ ≤ 28 * C₀ * ε₀ := by
        have := mul_le_mul_of_nonneg_left hθ1 (show 0 ≤ 28 * C₀ * ε₀ by positivity)
        linarith
      exact mul_le_mul_of_nonneg_right this hT0
    have h3 := mul_le_mul_of_nonneg_right h1 hP0
    have := hPle; rw [e1] at this
    linarith
  have hT2 : T ≤ b * M + G * P + c₂ * T := by
    have h1 : C₀ * (14 * ε₀ / θ + 14 * Lam) + 4 / θ ≤ G := by
      rw [hG, ← hLeq]
      have h5 : 14 * ε₀ / θ ≤ 14 / θ := div_le_div_of_nonneg_right (by linarith) hθ0.le
      have h6 := mul_le_mul_of_nonneg_left (add_le_add_left h5 (14 * Lam)) hC₀.le
      linarith
    have h3 := mul_le_mul_of_nonneg_right h1 hP0
    have := hTle; rw [e2] at this
    rw [hc₂]; linarith
  have hc₂4 : c₂ ≤ 1 / 4 := by rw [hc₂]; linarith
  have hcd : c₂ * G ≤ 1 / 16 := by rw [hc₂]; linarith
  obtain ⟨hTM, hPM⟩ := pert_absorb_PT hP0 hT0 hM0 ha0 hb0 hc₂0 hG0.le hP2 hT2 le_rfl hc₂4 hcd
  have hTM' : T ≤ cT * M := by rw [hcT]; linarith
  have hPM' : P ≤ cP * M := by
    rw [hcP]
    have := mul_le_mul_of_nonneg_left hTM' hc₂0
    linarith
  have hCM : 0 ≤ cP * M := by positivity
  refine ⟨fun x hx => ?_, fun x hx x' hx' => ?_⟩
  · have hxB : x ∈ ball x₀ ρ := ball_subset_ball (by linarith) hx
    have hd : ρ / 2 ≤ ρ - dist x x₀ := by have := mem_ball.1 hx; linarith
    have h1 := hPb x hxB
    have h2 := mul_le_mul_of_nonneg_right hd (norm_nonneg (fderiv ℝ u x))
    have h3 : 0 ≤ cT * M := by positivity
    have h4 : 0 ≤ cP * M := by positivity
    have h5 : P ≤ cP * M := hPM'
    show ρ * ‖fderiv ℝ u x‖ ≤ (2 * cP + 4 * cT) * M
    linarith
  · have hxB : x ∈ ball x₀ ρ := ball_subset_ball (by linarith) hx
    have hxB' : x' ∈ ball x₀ ρ := ball_subset_ball (by linarith) hx'
    have hd : ρ / 2 ≤ ρ - dist x x₀ := by have := mem_ball.1 hx; linarith
    have hd' : ρ / 2 ≤ ρ - dist x' x₀ := by have := mem_ball.1 hx'; linarith
    have hCM' : 0 ≤ (2 * cP + 4 * cT) * M := by positivity
    rcases eq_or_ne x x' with rfl | hne
    · simp
      positivity
    have hδ : 0 < dist x x' := dist_pos.2 hne
    have h1 := hTb x hxB x' hxB'
    have h2 : (ρ / 2) ^ s * (‖fderiv ℝ u x - fderiv ℝ u x'‖ / dist x x' ^ (α : ℝ)) ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (le_min hd hd') (by positivity)) (by positivity)) h1
    have h3 := pert_final_holder hρ hα0 hαle hδ hT0 h2
    refine h3.trans ?_
    have : 4 * T ≤ (2 * cP + 4 * cT) * M := by
      have := mul_nonneg hcP0 hM0
      linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)

end Existence
end EinsteinSmallDiameter
