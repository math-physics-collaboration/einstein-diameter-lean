import EinsteinSmallDiameter.Existence.Pointwise
import EinsteinSmallDiameter.G2.StandardForm
import EinsteinSmallDiameter.G2.StandardCoeffIdentities
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import EinsteinSmallDiameter.G2.HodgeExpand

/-!
# Type projections `π₁, π₇, π₂₇` and the operators `𝖲`, `𝖳` on `Λ³(ℝ⁷)*`

Definitions: `𝖲 = (4/3)π₁ + π₇ - π₂₇ = -1 + (7/3)π₁ + 2π₇`, `Θ'_φ = ∗𝖲`.
Gauge of Route A: `𝖳 = 1 - (7/9)π₁` (i.e. `c = (2/9, 1, 1)`).

Inner product on 3-forms: `⟪η, ζ⟫₃ = (1/6) ∑_{ijk} η(eᵢ,eⱼ,eₖ) ζ(eᵢ,eⱼ,eₖ)` (the standard one, for which
the elementary forms `eⁱʲᵏ`, `i<j<k`, are orthonormal). `Λ³₁ = ℝφ₀`, `|φ₀|² = 7`;
`Λ³₇ = span{ι_{eₘ}ψ₀}`, an orthogonal family with `|ι_{eₘ}ψ₀|² = 4` (exact).

Lemmas: `altInner3_phi0_phi0`, `altInner3_iotaPsi_iotaPsi`, `altInner3_phi0_iotaPsi`,
`altInner3_pullAlt_of_isometry`, `pullAlt_iotaPsi`.
Proved: linearity of `altInner3` and `pi1`, `pi1_pi1`, `pi1_pi7`, `pi7_pi1`, `pi7_pi7`, `opT_opTinv`, `opTinv_opT`,
`pi1_pullAlt`.
-/

open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

open G2 E7

/-- The standard inner product of 3-forms on `ℝ⁷`: `(1/6) ∑_{ijk} η_{ijk} ζ_{ijk}`. -/
noncomputable def altInner3 (η ζ : Alt 3) : ℝ :=
  (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, η ![e i, e j, e k] * ζ ![e i, e j, e k]

/-- `ι_{eₘ}ψ₀ ∈ Λ³₇`. -/
noncomputable def iotaPsi (m : Fin 7) : Alt 3 := psi0.curryLeft (e m)

/-- `π₁ η = (⟪η, φ₀⟫₃ / 7) φ₀`. -/
noncomputable def pi1 (η : Alt 3) : Alt 3 := (altInner3 η phi0 / 7) • phi0

/-- `π₇ η = ∑ₘ (⟪η, ι_{eₘ}ψ₀⟫₃ / 4) ι_{eₘ}ψ₀`. -/
noncomputable def pi7 (η : Alt 3) : Alt 3 := ∑ m, (altInner3 η (iotaPsi m) / 4) • iotaPsi m

/-- `π₂₇ = 1 - π₁ - π₇`. -/
noncomputable def pi27 (η : Alt 3) : Alt 3 := η - pi1 η - pi7 η

/-- `𝖲 = -1 + (7/3)π₁ + 2π₇` (`Θ'_φ = ∗𝖲`). -/
noncomputable def opS (η : Alt 3) : Alt 3 := -η + (7 / 3 : ℝ) • pi1 η + (2 : ℝ) • pi7 η

/-- The gauge weight of Route A, `𝖳 = 1 - (7/9)π₁`. -/
noncomputable def opT (η : Alt 3) : Alt 3 := η - (7 / 9 : ℝ) • pi1 η

/-- `𝖳⁻¹ = 1 + (7/2)π₁`. -/
noncomputable def opTinv (η : Alt 3) : Alt 3 := η + (7 / 2 : ℝ) • pi1 η

/-! ### Linearity of `altInner3` -/

theorem altInner3_add_left (η η' ζ : Alt 3) :
    altInner3 (η + η') ζ = altInner3 η ζ + altInner3 η' ζ := by
  unfold altInner3
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousAlternatingMap.add_apply]
  ring

theorem altInner3_smul_left (c : ℝ) (η ζ : Alt 3) :
    altInner3 (c • η) ζ = c * altInner3 η ζ := by
  unfold altInner3
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem altInner3_sum_left {ι : Type*} (s : Finset ι) (f : ι → Alt 3) (ζ : Alt 3) :
    altInner3 (∑ i ∈ s, f i) ζ = ∑ i ∈ s, altInner3 (f i) ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [altInner3]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, altInner3_add_left, ih]

/-! ### Lemmas: the inner products of the basis forms -/

/-- **Lemma.** `|φ₀|² = 7`. Proof: `G2.phi0_e` turns the triple sum into
`(1/6)∑ phiC i j k ²`; `G2.phiR_contract_two` (`∑_{jk} φ_{ajk}φ_{bjk} = 6δ_{ab}`) summed over `a`
gives `42`. -/
theorem altInner3_phi0_phi0 : altInner3 phi0 phi0 = 7 := by
  unfold altInner3
  simp only [phi0_e]
  have h : ∀ i : Fin 7, ∑ j, ∑ k, (phiC i j k : ℝ) * phiC i j k = 6 := by
    intro i
    have := phiC_contract_two i i
    have h2 : ((∑ k, ∑ l, phiC i k l * phiC i k l : ℤ) : ℝ) = 6 := by
      rw [this]; simp [dl]
    push_cast at h2; exact h2
  simp only [h]
  simp
  norm_num

/-- `ι_{eₘ}ψ₀` on a basis triple: `ψ_{m i j k}`. -/
theorem iotaPsi_e (m i j k : Fin 7) : iotaPsi m ![e i, e j, e k] = (psiC m i j k : ℝ) := by
  rw [← psi0_e]; rfl

/-- `φ_{iji}` vanishes. -/
theorem phiC_diag (i j : Fin 7) : phiC i j i = 0 := by revert i j; decide

/-- **Lemma.** `⟪ι_{eₘ}ψ₀, ι_{eₙ}ψ₀⟫₃ = 4δₘₙ`. Proof: `iotaPsi m ![e i, e j, e k] = psiC m i j k`
(`ContinuousAlternatingMap.curryLeft_apply`, `Matrix.vecCons`, `G2.psi0_e`), then the real form of
`G2.t5`-type identity `∑_{jkl} ψ_{mjkl}ψ_{njkl} = 24δₘₙ` (in `StandardCoeffIdentities.lean` or
`NearlyParallel/Algebra.lean` `psi_psi_contract`), divided by 6. -/
theorem altInner3_iotaPsi_iotaPsi (m n : Fin 7) :
    altInner3 (iotaPsi m) (iotaPsi n) = 4 * (if m = n then 1 else 0) := by
  unfold altInner3
  simp only [iotaPsi_e]
  have := psiC_contract_three m n
  have h2 : ((∑ j, ∑ k, ∑ l, psiC m j k l * psiC n j k l : ℤ) : ℝ) = 24 * (dl m n : ℤ) := by
    rw [this]; push_cast; ring
  push_cast at h2
  rw [h2]
  by_cases h : m = n <;> simp [dl, h] <;> norm_num

/-- **Lemma.** `φ₀ ⊥ Λ³₇`: `⟪φ₀, ι_{eₘ}ψ₀⟫₃ = 0`. Proof: `(1/6)∑ φ_{ijk}ψ_{mijk}`; the table
identity `∑_{ijk} φ_{ijk} ψ_{mijk} = 0` (`G2.t4` contracted once more: `∑_{ab}φ_{iab}ψ_{jkab}
= 4φ_{ijk}` and `∑_{i}φ_{iik} = 0`), or per `m` by `decide +kernel` on the integer tables (343
terms per `m`). -/
theorem altInner3_phi0_iotaPsi (m : Fin 7) : altInner3 phi0 (iotaPsi m) = 0 := by
  unfold altInner3
  simp only [iotaPsi_e, phi0_e]
  have h : ∀ i : Fin 7, ∑ j, ∑ k, (phiC i j k : ℝ) * psiC m i j k = 0 := by
    intro i
    have := phiC_psiC_two i m i
    rw [phiC_diag] at this
    have h2 : ((∑ k, ∑ l, phiC i k l * psiC m i k l : ℤ) : ℝ) = 0 := by
      rw [this]; simp
    push_cast at h2; exact h2
  simp [h]

/-- The symmetric companion of `altInner3_phi0_iotaPsi` (by symmetry of the
defining sum). -/
theorem altInner3_iotaPsi_phi0 (m : Fin 7) : altInner3 (iotaPsi m) phi0 = 0 := by
  rw [← altInner3_phi0_iotaPsi m]
  simp only [altInner3]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### Projection identities -/

theorem pi1_pi1 (η : Alt 3) : pi1 (pi1 η) = pi1 η := by
  unfold pi1
  rw [altInner3_smul_left, altInner3_phi0_phi0]
  congr 1
  field_simp

theorem pi7_pi1 (η : Alt 3) : pi7 (pi1 η) = 0 := by
  unfold pi7 pi1
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [altInner3_smul_left, altInner3_phi0_iotaPsi]
  simp

theorem pi1_pi7 (η : Alt 3) : pi1 (pi7 η) = 0 := by
  unfold pi1 pi7
  rw [altInner3_sum_left]
  have : ∑ m, altInner3 ((altInner3 η (iotaPsi m) / 4) • iotaPsi m) phi0 = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [altInner3_smul_left, altInner3_iotaPsi_phi0]
    simp
  rw [this]
  simp

theorem altInner3_pi7_iotaPsi (η : Alt 3) (n : Fin 7) :
    altInner3 (pi7 η) (iotaPsi n) = altInner3 η (iotaPsi n) := by
  unfold pi7
  rw [altInner3_sum_left, Finset.sum_eq_single n]
  · rw [altInner3_smul_left, altInner3_iotaPsi_iotaPsi, if_pos rfl]; ring
  · intro m _ hmn
    rw [altInner3_smul_left, altInner3_iotaPsi_iotaPsi, if_neg hmn]; ring
  · intro h; exact absurd (Finset.mem_univ n) h

theorem pi7_pi7 (η : Alt 3) : pi7 (pi7 η) = pi7 η := by
  show ∑ n, (altInner3 (pi7 η) (iotaPsi n) / 4) • iotaPsi n = pi7 η
  simp only [altInner3_pi7_iotaPsi]
  rfl

theorem pi1_add (η ζ : Alt 3) : pi1 (η + ζ) = pi1 η + pi1 ζ := by
  unfold pi1; rw [altInner3_add_left, add_div, add_smul]

theorem pi1_smul (c : ℝ) (η : Alt 3) : pi1 (c • η) = c • pi1 η := by
  unfold pi1; rw [altInner3_smul_left, smul_smul, mul_div_assoc]

/-- `𝖳 𝖳⁻¹ = 1`. -/
theorem opT_opTinv (η : Alt 3) : opT (opTinv η) = η := by
  simp only [opT, opTinv, pi1_add, pi1_smul, pi1_pi1]
  module

/-- `𝖳⁻¹ 𝖳 = 1`. -/
theorem opTinv_opT (η : Alt 3) : opTinv (opT η) = η := by
  have hlin : pi1 (opT η) = (2 / 9 : ℝ) • pi1 η := by
    have h : opT η = η + (-(7 / 9) : ℝ) • pi1 η := by rw [opT]; module
    rw [h, pi1_add, pi1_smul, pi1_pi1]
    module
  rw [opTinv, hlin, opT]
  module

/-! ### Equivariance under the stabiliser of `φ₀` -/

/-- `altInner3` is the library's inner product `TauCeti.alternatingFormInner` of 3-forms
(`inner_expand`). -/
theorem altInner3_eq_formInner (η ζ : Alt 3) :
    altInner3 η ζ = TauCeti.alternatingFormInner E7 3 η ζ := by
  rw [inner_expand, sum_pi_three]
  unfold altInner3
  simp only [ecoef, Nat.factorial]
  norm_num
  have hf : ∀ i j k : Fin 7, (fun i_1 => e (![i, j, k] i_1)) = ![e i, e j, e k] := by
    intro i j k; funext x; fin_cases x <;> rfl
  simp only [hf]

/-- **Lemma.** A linear isometry preserves `⟪·,·⟫₃`: if `‖Av‖ = ‖v‖` for all `v`, then
`⟪A^*η, A^*ζ⟫₃ = ⟪η, ζ⟫₃`. Proof: `⟪η,ζ⟫₃` is basis independent for orthonormal bases
(`altInner3` equals `(1/6)∑ η(bᵢ,bⱼ,bₖ)ζ(bᵢ,bⱼ,bₖ)` for any orthonormal basis `b`: expand
`η(bᵢ,…)` multilinearly in the standard basis, `G2.multilinear_expand`, and use
`∑ᵢ ⟪bᵢ,eₐ⟫⟪bᵢ,e_c⟫ = δ_{ac}`); apply it with `bᵢ = A eᵢ`, orthonormal since `A` preserves inner
products (polarisation). -/
theorem altInner3_pullAlt_of_isometry (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (η ζ : Alt 3) :
    altInner3 (pullAlt (A : E7 →L[ℝ] E7) η) (pullAlt (A : E7 →L[ℝ] E7) ζ) = altInner3 η ζ := by
  rw [altInner3_eq_formInner, altInner3_eq_formInner]
  let L : E7 ≃ₗᵢ[ℝ] E7 := { A.toLinearEquiv with norm_map' := hA }
  rw [TauCeti.alternatingFormInner_eq_sum eb, TauCeti.alternatingFormInner_eq_sum (eb.map L)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : (eb.map L : Fin 7 → E7) ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
    (A : E7 →L[ℝ] E7) ∘ (eb ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    funext i; simp [L]
  rw [this]
  rfl

/-- `π₁` commutes with automorphisms fixing `φ₀` that are isometries. -/
theorem pi1_pullAlt (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (h : pullAlt (A : E7 →L[ℝ] E7) phi0 = phi0) (η : Alt 3) :
    pi1 (pullAlt (A : E7 →L[ℝ] E7) η) = pullAlt (A : E7 →L[ℝ] E7) (pi1 η) := by
  unfold pi1
  have h1 : altInner3 (pullAlt (A : E7 →L[ℝ] E7) η) phi0 = altInner3 η phi0 := by
    conv_lhs => rw [← h]
    exact altInner3_pullAlt_of_isometry A hA η phi0
  rw [h1]
  have hs : pullAlt (A : E7 →L[ℝ] E7) ((altInner3 η phi0 / 7) • phi0) =
      (altInner3 η phi0 / 7) • pullAlt (A : E7 →L[ℝ] E7) phi0 := by ext v; rfl
  rw [hs, h]

/-- **Lemma.** The span `Λ³₇` is preserved by the stabiliser: for `A` fixing `φ₀` (hence an
isometry fixing `ψ₀`, `G2Frame.lean`), `A^*(ι_{eₘ}ψ₀) = ∑ₙ ⟪A⁻¹... ⟫`; precisely
`A^*(ι_v ψ₀) = ι_{A⁻¹v} ψ₀` (from `A^*ψ₀ = ψ₀`: evaluate). Stated for vectors: if `A^*ψ₀ = ψ₀`
then `(ψ₀.curryLeft v) ∘ A = ψ₀.curryLeft (A⁻¹ v)`. -/
theorem pullAlt_iotaPsi (A : E7 ≃L[ℝ] E7) (h : pullAlt (A : E7 →L[ℝ] E7) psi0 = psi0) (v : E7) :
    pullAlt (A : E7 →L[ℝ] E7) (psi0.curryLeft v) = psi0.curryLeft (A.symm v) := by
  ext w
  have h1 : psi0 (Matrix.vecCons (A.symm v) w) =
      (pullAlt (A : E7 →L[ℝ] E7) psi0) (Matrix.vecCons (A.symm v) w) := by rw [h]
  simp only [pullAlt] at h1 ⊢
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply] at h1 ⊢
  rw [h1]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

end Existence
end EinsteinSmallDiameter
