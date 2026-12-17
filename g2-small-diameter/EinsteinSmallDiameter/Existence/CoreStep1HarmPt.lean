import EinsteinSmallDiameter.Existence.CoreFrameAux
import EinsteinSmallDiameter.G2.HodgeItems2

/-!
# Pointwise algebra at the standard form `φ₀` for `fN_codiff_zero'` (a modified harmonicity lemma)

Everything here is an identity of forms on `ℝ⁷`
at `φ₀` (orientation `o7`, `vol = -e⁰¹²³⁴⁵⁶`), proved from the identities of `G2/Hodge*.lean`
(`interior_phi0`, `interior_psi0`, `iota_phi0_wedge_phi0`, `inner_interior_phi0`).
* `star_pi7_phi0`: `∗π₇η = α₀(η) ∧ φ₀` with `α₀(η) = -(1/4) ∗(η ∧ φ₀)`;
* `star_opS_phi0`, `star_opT_phi0`: `∗𝖲η`, `∗𝖳η` in terms of `∗η`, `f = ⟨η,φ₀⟩/7`, `α₀`;
* `gauge_algebra`: `⟨ι_uφ, ∗((14/9) a∧ψ + 2 ω∧φ)⟩ = 0 ∀u` implies `(14/3)∗a + 4 ω∧ψ = 0`
  (this is `π₇ d*(𝖳η) = 0 ⇒ P = -(7/18) X` followed by `∧ψ`: `(7/6)∗df = -dα∧ψ`).
-/

open scoped RealInnerProductSpace
open Module TauCeti

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1HarmPt

open G2 E7

/-- `altInner2` is the library's inner product of 2-forms. -/
theorem altInner2_eq_formInner (α β : Alt 2) :
    altInner2 α β = TauCeti.alternatingFormInner E7 2 α β := by
  rw [inner_expand, sum_pi_two]
  unfold altInner2
  simp only [ecoef, Nat.factorial]
  norm_num
  have hf : ∀ i j : Fin 7, (fun i_1 => e (![i, j] i_1)) = ![e i, e j] := by
    intro i j; funext x; fin_cases x <;> rfl
  simp only [hf]

/-- Every one-form is `u♭`. -/
theorem exists_flat (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) : ∃ u : E7, a = flat u := by
  obtain ⟨L, hL⟩ := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).surjective a
  obtain ⟨u, hu⟩ := (InnerProductSpace.toDual ℝ E7).surjective L
  refine ⟨u, ?_⟩
  rw [← hL]
  unfold flat
  have : (innerSL ℝ u : E7 →L[ℝ] ℝ) = L := by
    rw [← hu]; rfl
  rw [this]; rfl

theorem inner1_flat (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (u : E7) :
    alternatingFormInner E7 1 a (flat u) = a ![u] := by
  obtain ⟨v, rfl⟩ := exists_flat a
  rw [inner_expand, sum_pi_one]
  simp only [ecoef_flat, Nat.factorial]
  have h1 : (flat v) ![u] = ⟪v, u⟫ := by
    simp [flat]
  rw [h1, inner_eq]
  simp


/-- Graded commutativity of `wedgeN`. -/
theorem wedgeN_comm {k l n : ℕ} (h : k + l = n) (h' : l + k = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h α β v = (-1 : ℝ) ^ (k * l) * wedgeN h' β α v := by
  rw [wedgeN_apply, wedgeN_apply, ContinuousAlternatingMap.wedge_comm]
  have : ((v ∘ Fin.cast h) ∘ Fin.cast (Nat.add_comm l k)) = v ∘ Fin.cast h' := by
    funext i; rfl
  rw [this]; rfl

/-- `α ∧ ⋆β = ⟨α, β⟩ vol` evaluated on the standard frame (`vol(e) = -1`). -/
theorem wedgeN_star_top {k l : ℕ} (h : k + l = 7) (α β : E7 [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeN h α (o7.formHodgeStar (deg7 h) β) (fun i => e i) = -alternatingFormInner E7 k α β := by
  rw [wedgeN_apply, o7.wedge_formHodgeStar_apply]
  have h3 : o7.volumeForm (((fun i => e i) ∘ Fin.cast h) ∘ finCongr (deg7 h |>.trans finrank_E7.out).symm)
      = -1 := by
    rw [← vol_e_id]; congr 1
  rw [h3]; ring

/-- Non-degeneracy of the wedge pairing, tested on the standard frame only. -/
theorem wedge_ext_e {k l : ℕ} (h : k + l = 7) (γ γ' : E7 [⋀^Fin l]→L[ℝ] ℝ)
    (H : ∀ α : E7 [⋀^Fin k]→L[ℝ] ℝ, wedgeN h α γ (fun i => e i) = wedgeN h α γ' (fun i => e i)) :
    γ = γ' := by
  set β := (o7.formHodgeStar (deg7 h)).symm (γ - γ') with hβ
  have hδ : o7.formHodgeStar (deg7 h) β = γ - γ' := by simp [hβ]
  have h1 := wedgeN_star_top h β β
  rw [hδ] at h1
  have h2 : wedgeN h β (γ - γ') (fun i => e i) = 0 := by
    have e1 := H β
    rw [wedgeN_apply, wedgeN_apply] at e1
    have e2 : β.wedge γ = β.wedge γ' + β.wedge (γ - γ') := by
      rw [← ContinuousAlternatingMap.wedge_add_right]; congr 1; abel
    rw [e2] at e1
    rw [wedgeN_apply]
    simpa using e1
  rw [h2] at h1
  have h4 : alternatingFormInner E7 k β β = 0 := by linarith
  have h5 : β = 0 := alternatingFormInner_self_eq_zero.1 h4
  rw [h5, map_zero] at hδ
  exact sub_eq_zero.1 hδ.symm


/-- `⋆(u♭ ∧ ψ₀) = ι_u φ₀` (item 1 of the pointwise identities). -/
theorem star_flat_wedge_psi0 (u : E7) :
    o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeN (show 1 + 4 = 5 from rfl) (flat u) psi0) =
      phi0.curryLeft u := by
  rw [interior_phi0]
  have : wedgeN (show 1 + 4 = 5 from rfl) (flat u) psi0 = wedgeCovector u 4 psi0 := by
    ext w
    rw [wedgeN_apply, wedgeCovector_eq_wedge]
  exact congrArg (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))) this

/-- `u♭ ∧ ψ₀ = ⋆ ι_u φ₀`. -/
theorem flat_wedge_psi0_eq (u : E7) :
    wedgeN (show 1 + 4 = 5 from rfl) (flat u) psi0 =
      o7.formHodgeStar (deg7 (show 2 + 5 = 7 from rfl)) (phi0.curryLeft u) := by
  rw [← star_flat_wedge_psi0, o7.formHodgeStar_formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
    (deg7 (show 2 + 5 = 7 from rfl))]
  norm_num

/-- Symmetry of `β ↦ ⋆(β ∧ φ₀)` on 2-forms. -/
theorem star_wedge_phi0_symm (β γ : E7 [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner E7 2 β (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
      (wedgeN (show 2 + 3 = 5 from rfl) γ phi0)) =
    alternatingFormInner E7 2 γ (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
      (wedgeN (show 2 + 3 = 5 from rfl) β phi0)) := by
  have key : ∀ β γ : E7 [⋀^Fin 2]→L[ℝ] ℝ, alternatingFormInner E7 2 β
      (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeN (show 2 + 3 = 5 from rfl) γ phi0)) =
      -wedgeN (show 2 + 5 = 7 from rfl) β (wedgeN (show 2 + 3 = 5 from rfl) γ phi0) (fun i => e i) := by
    intro β γ
    have h1 := wedgeN_star_top (show 2 + 5 = 7 from rfl) β
      (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeN (show 2 + 3 = 5 from rfl) γ phi0))
    rw [o7.formHodgeStar_formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
      (deg7 (show 2 + 5 = 7 from rfl))] at h1
    norm_num at h1
    linarith
  rw [key, key]
  refine congrArg (fun x => -x) ?_
  have a1 := wedgeN_assoc (show 2 + 2 = 4 from rfl) (show 2 + 3 = 5 from rfl) (show 2 + 5 = 7 from rfl)
    (show 4 + 3 = 7 from rfl) β γ phi0 (fun i => e i)
  have a2 := wedgeN_assoc (show 2 + 2 = 4 from rfl) (show 2 + 3 = 5 from rfl) (show 2 + 5 = 7 from rfl)
    (show 4 + 3 = 7 from rfl) γ β phi0 (fun i => e i)
  rw [a1, a2, wedgeN_apply, wedgeN_apply]
  have hc : ∀ w : Fin 4 → E7, wedgeN (show 2 + 2 = 4 from rfl) β γ w =
      wedgeN (show 2 + 2 = 4 from rfl) γ β w := by
    intro w
    rw [wedgeN_comm (show 2 + 2 = 4 from rfl) (show 2 + 2 = 4 from rfl) β γ w]
    norm_num
  have : wedgeN (show 2 + 2 = 4 from rfl) β γ = wedgeN (show 2 + 2 = 4 from rfl) γ β := by
    ext w; exact hc w
  rw [this]


/-- The pairing of `ι_u φ₀` with `⋆(c₁ a ∧ ψ₀ + c₂ ω ∧ φ₀)`. -/
theorem pair_iota_star_Xi (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (ω : E7 [⋀^Fin 2]→L[ℝ] ℝ) (c₁ c₂ : ℝ) (u : E7) :
    alternatingFormInner E7 2 (phi0.curryLeft u)
      (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
        (c₁ • wedgeN (show 1 + 4 = 5 from rfl) a psi0 + c₂ • wedgeN (show 2 + 3 = 5 from rfl) ω phi0)) =
      3 * c₁ * a ![u] + 2 * c₂ * alternatingFormInner E7 2 ω (phi0.curryLeft u) := by
  obtain ⟨v, rfl⟩ := exists_flat a
  rw [map_add, map_smul, map_smul, star_flat_wedge_psi0,
    map_add (alternatingFormInner E7 2 (phi0.curryLeft u)),
    map_smul (alternatingFormInner E7 2 (phi0.curryLeft u)),
    map_smul (alternatingFormInner E7 2 (phi0.curryLeft u)),
    star_wedge_phi0_symm, iota_phi0_wedge_phi0,
    map_smul, o7.formHodgeStar_formHodgeStar (deg7 (show 2 + 5 = 7 from rfl))
      (deg7 (show 5 + 2 = 7 from rfl))]
  simp only [inner_interior_phi0]
  have : (flat v) ![u] = ⟪v, u⟫ := by simp [flat]
  rw [this, real_inner_comm]
  norm_num
  ring

/-- **The gauge algebra at `φ₀`.** If `⟨ι_uφ, ⋆((14/9) a ∧ ψ + 2 ω ∧ φ)⟩ = 0` for all `u`, then
`(14/3) ⋆a + 4 ω ∧ ψ = 0`. -/
theorem wedgeN_smul_right {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (c : ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h α (c • β) v = c * wedgeN h α β v := by
  rw [wedgeN_apply, wedgeN_apply, wedge_smul_right_apply]

theorem wedgeN_add_right {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β γ : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h α (β + γ) v = wedgeN h α β v + wedgeN h α γ v := by
  rw [wedgeN_apply, wedgeN_apply, wedgeN_apply, ContinuousAlternatingMap.wedge_add_right]; rfl

theorem wedgeN_zero_right {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h α (0 : E7 [⋀^Fin l]→L[ℝ] ℝ) v = 0 := by
  rw [wedgeN_apply]; simp

theorem gauge_algebra (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (ω : E7 [⋀^Fin 2]→L[ℝ] ℝ)
    (H : ∀ u : E7, alternatingFormInner E7 2 (phi0.curryLeft u)
      (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
        ((14 / 9 : ℝ) • wedgeN (show 1 + 4 = 5 from rfl) a psi0 +
          (2 : ℝ) • wedgeN (show 2 + 3 = 5 from rfl) ω phi0)) = 0) :
    (14 / 3 : ℝ) • o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) a +
      (4 : ℝ) • wedgeN (show 2 + 4 = 6 from rfl) ω psi0 = 0 := by
  have H' : ∀ u : E7, (14 / 3 : ℝ) * a ![u] + 4 * alternatingFormInner E7 2 ω (phi0.curryLeft u) = 0 := by
    intro u
    have := H u
    rw [pair_iota_star_Xi] at this
    linarith
  refine wedge_ext_e (k := 1) (l := 6) (show 1 + 6 = 7 from rfl) _ _ (fun α => ?_)
  obtain ⟨u, rfl⟩ := exists_flat α
  have h1 : wedgeN (show 1 + 6 = 7 from rfl) (flat u) (o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) a)
      (fun i => e i) = -(a ![u]) := by
    rw [wedgeN_star_top, alternatingFormInner_comm, inner1_flat]
  have h2 : wedgeN (show 1 + 6 = 7 from rfl) (flat u) (wedgeN (show 2 + 4 = 6 from rfl) ω psi0)
      (fun i => e i) = -alternatingFormInner E7 2 ω (phi0.curryLeft u) := by
    rw [wedgeN_assoc (show 1 + 2 = 3 from rfl) (show 2 + 4 = 6 from rfl) (show 1 + 6 = 7 from rfl)
      (show 3 + 4 = 7 from rfl)]
    have hc : wedgeN (show 1 + 2 = 3 from rfl) (flat u) ω = wedgeN (show 2 + 1 = 3 from rfl) ω (flat u) := by
      ext w
      rw [wedgeN_comm (show 1 + 2 = 3 from rfl) (show 2 + 1 = 3 from rfl)]
      norm_num
    rw [hc, ← wedgeN_assoc (show 2 + 1 = 3 from rfl) (show 1 + 4 = 5 from rfl) (show 2 + 5 = 7 from rfl)
      (show 3 + 4 = 7 from rfl), flat_wedge_psi0_eq, wedgeN_star_top]
  have h3 : ∀ (c d : ℝ) (x y : E7 [⋀^Fin 6]→L[ℝ] ℝ), wedgeN (show 1 + 6 = 7 from rfl) (flat u)
      (c • x + d • y) (fun i => e i) =
      c * wedgeN (show 1 + 6 = 7 from rfl) (flat u) x (fun i => e i) +
        d * wedgeN (show 1 + 6 = 7 from rfl) (flat u) y (fun i => e i) := by
    intro c d x y
    rw [wedgeN_add_right, wedgeN_smul_right, wedgeN_smul_right]
  have h0 : wedgeN (show 1 + 6 = 7 from rfl) (flat u) (0 : E7 [⋀^Fin 6]→L[ℝ] ℝ) (fun i => e i) = 0 := by
    exact wedgeN_zero_right _ _ _
  rw [h0, h3, h1, h2]
  linarith [H' u]


theorem wedgeN_smul_left {k l n : ℕ} (h : k + l = n) (c : ℝ) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h (c • α) β v = c * wedgeN h α β v := by
  rw [wedgeN_apply, wedgeN_apply, ContinuousAlternatingMap.wedge_smul_left]; rfl

theorem wedgeN_smul_left_form {k l n : ℕ} (h : k + l = n) (c : ℝ) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) : wedgeN h (c • α) β = c • wedgeN h α β := by
  ext v; rw [wedgeN_smul_left]; rfl

theorem wedgeN_neg_right {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h α (-β) v = -wedgeN h α β v := by
  rw [← neg_one_smul ℝ β, wedgeN_smul_right]; ring

theorem wedgeN_neg_left {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h (-α) β v = -wedgeN h α β v := by
  rw [← neg_one_smul ℝ α, wedgeN_smul_left]; ring

/-- `⟨η, ι_u ψ₀⟩ = ⟪ν(η), u⟫`. -/
theorem inner3_iota (η : Alt 3) (u : E7) :
    alternatingFormInner E7 3 η (psi0.curryLeft u) = ⟪cfaNu η, u⟫ := by
  rw [← altInner3_eq_formInner, cfa_altInner3_iota, inner_eq]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- `u♭ ∧ φ₀ = -⋆ ι_u ψ₀`. -/
theorem flat_wedge_phi0_eq (u : E7) :
    wedgeN (show 1 + 3 = 4 from rfl) (flat u) phi0 =
      -o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (psi0.curryLeft u) := by
  have h1 : wedgeN (show 1 + 3 = 4 from rfl) (flat u) phi0 = wedgeCovector u 3 phi0 := by
    ext w
    rw [wedgeN_apply, wedgeCovector_eq_wedge]
  rw [interior_psi0, map_neg, o7.formHodgeStar_formHodgeStar (deg7 (show 4 + 3 = 7 from rfl))
    (deg7 (show 3 + 4 = 7 from rfl))]
  rw [h1]
  norm_num

/-- `η ∧ φ₀ = ⋆ ν(η)♭` for every 3-form `η`. -/
theorem wedge_phi0_eq_star (η : Alt 3) :
    wedgeN (show 3 + 3 = 6 from rfl) η phi0 =
      o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (flat (cfaNu η)) := by
  refine wedge_ext_e (k := 1) (l := 6) (show 1 + 6 = 7 from rfl) _ _ (fun α => ?_)
  obtain ⟨u, rfl⟩ := exists_flat α
  rw [wedgeN_star_top, inner1_flat]
  rw [wedgeN_assoc (show 1 + 3 = 4 from rfl) (show 3 + 3 = 6 from rfl) (show 1 + 6 = 7 from rfl)
    (show 4 + 3 = 7 from rfl)]
  have hc : wedgeN (show 1 + 3 = 4 from rfl) (flat u) η = -wedgeN (show 3 + 1 = 4 from rfl) η (flat u) := by
    ext w
    rw [wedgeN_comm (show 1 + 3 = 4 from rfl) (show 3 + 1 = 4 from rfl)]
    norm_num
  rw [hc]
  rw [wedgeN_neg_left, ← wedgeN_assoc (show 3 + 1 = 4 from rfl) (show 1 + 3 = 4 from rfl) (show 3 + 4 = 7 from rfl)
    (show 4 + 3 = 7 from rfl), flat_wedge_phi0_eq, wedgeN_neg_right, wedgeN_star_top, inner3_iota]
  have hf : (flat u) ![cfaNu η] = ⟪u, cfaNu η⟫ := by simp [flat]
  rw [hf, real_inner_comm]; ring

/-- `⋆(η ∧ φ₀) = ν(η)♭`. -/
theorem star_wedge_phi0_eq (η : Alt 3) :
    o7.formHodgeStar (deg7 (show 6 + 1 = 7 from rfl)) (wedgeN (show 3 + 3 = 6 from rfl) η phi0) =
      flat (cfaNu η) := by
  rw [wedge_phi0_eq_star, o7.formHodgeStar_formHodgeStar (deg7 (show 1 + 6 = 7 from rfl))
    (deg7 (show 6 + 1 = 7 from rfl))]
  norm_num

/-- The one-form `α₀(η) = -(1/4) ⋆(η ∧ φ₀)` (so `π₇ η = -ι_{α₀♯}ψ₀`, `⋆π₇η = α₀ ∧ φ₀`). -/
noncomputable def alpha0 (η : Alt 3) : E7 [⋀^Fin 1]→L[ℝ] ℝ :=
  (-(1 / 4 : ℝ)) • o7.formHodgeStar (deg7 (show 6 + 1 = 7 from rfl))
    (wedgeN (show 3 + 3 = 6 from rfl) η phi0)

/-- `⋆π₇η = α₀(η) ∧ φ₀`. -/
theorem star_pi7_phi0 (η : Alt 3) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (pi7 η) =
      wedgeN (show 1 + 3 = 4 from rfl) (alpha0 η) phi0 := by
  rw [alpha0, wedgeN_smul_left_form, star_wedge_phi0_eq, flat_wedge_phi0_eq, cfa_pi7_eq, map_smul]
  module


/-- `⋆(𝖲η) = -⋆η + (7/3) f ψ₀ + 2 α₀(η) ∧ φ₀`, `f = ⟨η, φ₀⟩/7`. -/
theorem star_opS_phi0 (η : Alt 3) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS η) =
      -o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) η +
        (7 / 3 * (altInner3 η phi0 / 7) : ℝ) • psi0 +
        (2 : ℝ) • wedgeN (show 1 + 3 = 4 from rfl) (alpha0 η) phi0 := by
  unfold opS pi1
  rw [map_add, map_add, map_neg, map_smul, map_smul, map_smul, hodgeStar_phi0, star_pi7_phi0, smul_smul]

/-- `⋆(𝖳η) = ⋆η - (7/9) f ψ₀`. -/
theorem star_opT_phi0 (η : Alt 3) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opT η) =
      o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) η - (7 / 9 * (altInner3 η phi0 / 7) : ℝ) • psi0 := by
  unfold opT pi1
  rw [map_sub, map_smul, map_smul, hodgeStar_phi0, smul_smul]

end CoreStep1HarmPt
end Existence
end EinsteinSmallDiameter
