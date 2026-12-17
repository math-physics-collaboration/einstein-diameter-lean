import EinsteinSmallDiameter.Approx.CFBoundAux2

/-!
# ACoreRefReading1: generic calculus for `aCore_refReading` (U3)

* `DopG W l g`: iterated derivative of `g` along the vector fields `W a` (index type arbitrary), head of the list applied last;
* `DopG_comp_intertwine`: transport along a map `Λ` that intertwines the fields;
* `coord_of_frame`: bounds of all iterated derivatives (order `≤ 3`) of `f : ℝ³ → ℝ` at `x` from bounds of the frame derivatives
  `DopG Z l f x` (`|l| ≤ 3`), when `Z` is a frame of `ℝ³` with smooth dual coframe `m` whose jets at `x` are bounded.
-/

open scoped ContDiff
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ACoreRR

open Construction

noncomputable def DopG {ι C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (W : ι → C → C) :
    List ι → (C → ℝ) → C → ℝ
  | [], g => g
  | a :: l, g => fun c ↦ fderiv ℝ (DopG W l g) c (W a c)

theorem DopG_contDiff {ι C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (W : ι → C → C)
    (hW : ∀ a, ContDiff ℝ ∞ (W a)) {g : C → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ l : List ι, ContDiff ℝ ∞ (DopG W l g) := by
  intro l
  induction l with
  | nil => exact hg
  | cons a l ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply (hW a)

theorem DopG_append {ι C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (W : ι → C → C) (g : C → ℝ)
    (a : ι) : ∀ l : List ι, DopG W (l ++ [a]) g = DopG W l (DopG W [a] g) := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (fun c ↦ fderiv ℝ (DopG W (l ++ [a]) g) c (W b c)) = fun c ↦ fderiv ℝ (DopG W l (DopG W [a] g)) c (W b c)
    rw [ih]

theorem DopG_comp_intertwine {ι C₁ C₂ : Type*} [NormedAddCommGroup C₁] [NormedSpace ℝ C₁]
    [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] (W₁ : ι → C₁ → C₁) (W₂ : ι → C₂ → C₂)
    (hW₂ : ∀ a, ContDiff ℝ ∞ (W₂ a)) (Λ : C₁ → C₂) (hΛ : ContDiff ℝ ∞ Λ)
    (hint : ∀ a z, fderiv ℝ Λ z (W₁ a z) = W₂ a (Λ z))
    {V : Set C₂} (hV : IsOpen V) (g : C₂ → ℝ) (hg : ∀ c ∈ V, ContDiffAt ℝ ∞ g c) :
    ∀ (l : List ι) z, Λ z ∈ V → DopG W₁ l (g ∘ Λ) z = DopG W₂ l g (Λ z) := by
  intro l
  induction l with
  | nil => intro z _; rfl
  | cons a l ih =>
    intro z hz
    have hev : DopG W₁ l (g ∘ Λ) =ᶠ[nhds z] (DopG W₂ l g) ∘ Λ := by
      have : Λ ⁻¹' V ∈ nhds z := hΛ.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hz)
      filter_upwards [this] with w hw using ih w hw
    have hc : ∀ c ∈ V, ContDiffAt ℝ ∞ (DopG W₂ l g) c := by
      clear ih hev hz
      induction l with
      | nil => exact hg
      | cons b l ih2 =>
        intro c hc
        exact ((ih2 c hc).fderiv_right (m := ∞) (by simp)).clm_apply (hW₂ b).contDiffAt
    have hd : DifferentiableAt ℝ (DopG W₂ l g) (Λ z) := (hc (Λ z) hz).differentiableAt (by simp)
    show fderiv ℝ (DopG W₁ l (g ∘ Λ)) z (W₁ a z) = fderiv ℝ (DopG W₂ l g) (Λ z) (W₂ a (Λ z))
    rw [hev.fderiv_eq, fderiv_comp z hd (hΛ.differentiable (by simp) z)]
    simp [hint]

/-- Frame derivatives control all derivatives (order `≤ 3`) at a point; the constant `K` depends only on `k` and the bound `M`
of the jets of the dual coframe. -/
theorem coord_of_frame : ∀ k : ℕ, k ≤ 3 → ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Z : Fin 3 → E3 → E3) (m : Fin 3 → E3 → (E3 →L[ℝ] ℝ)),
    (∀ a, ContDiff ℝ ∞ (Z a)) → (∀ a, ContDiff ℝ ∞ (m a)) →
    (∀ u (φ : E3 →L[ℝ] ℝ), φ = ∑ a, (φ (Z a u)) • m a u) → ∀ x : E3,
    (∀ a, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (m a) x‖ ≤ M) →
    ∀ f : E3 → ℝ, ContDiff ℝ ∞ f → ∀ B : ℝ, 0 ≤ B →
      (∀ l : List (Fin 3), l.length ≤ k → |DopG Z l f x| ≤ B) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ K * B := by
  intro k
  induction k with
  | zero =>
    intro _ M hM
    refine ⟨1, zero_le_one, fun Z m hZ hm hdual x hmb f hf B hB h j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    have := h [] (by simp)
    simpa [DopG] using this
  | succ k ih =>
    intro hk M hM
    obtain ⟨K, hK0, hK⟩ := ih (by omega) M hM
    refine ⟨max 1 (3 * 8 * K * M), le_trans zero_le_one (le_max_left _ _),
      fun Z m hZ hm hdual x hmb f hf B hB h j hj ↦ ?_⟩
    have hKB : 0 ≤ max 1 (3 * 8 * K * M) := le_trans zero_le_one (le_max_left _ _)
    rcases j with _ | j'
    · have := h [] (by simp)
      simp only [norm_iteratedFDeriv_zero]
      have h0 : |f x| ≤ B := by simpa [DopG] using this
      rw [Real.norm_eq_abs]
      exact h0.trans (by nlinarith [le_max_left 1 (3 * 8 * K * M)])
    · -- `D^{j'+1} f = D^{j'} (D f)`, `D f = ∑ a, (Z_a f) • m_a`
      set ga : Fin 3 → E3 → ℝ := fun a ↦ DopG Z [a] f with hga
      have hgaS : ∀ a, ContDiff ℝ ∞ (ga a) := fun a ↦ DopG_contDiff Z hZ hf [a]
      have hfd : fderiv ℝ f = fun y ↦ ∑ a, (ga a y) • m a y := by
        funext y
        have := hdual y (fderiv ℝ f y)
        rw [this]
        simp [hga, DopG]
      have hga_b : ∀ a, ∀ i ≤ j', ‖iteratedFDeriv ℝ i (ga a) x‖ ≤ K * B := by
        intro a i hi
        have := hK Z m hZ hm hdual x hmb (ga a) (hgaS a) B hB (fun l hl ↦ by
          have := h (l ++ [a]) (by simp; omega)
          rw [DopG_append] at this
          exact this) i (by omega)
        exact this
      rw [← norm_iteratedFDeriv_fderiv, hfd]
      have hcd : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
          ContDiffAt ℝ j' (fun y ↦ (ga a y) • m a y) x := fun a _ ↦
        ((hgaS a).smul (hm a)).contDiffAt.of_le (by exact_mod_cast le_top)
      rw [iteratedFDeriv_fun_sum_apply hcd]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
          ‖iteratedFDeriv ℝ j' (fun y ↦ (ga a y) • m a y) x‖ ≤ 8 * K * M * B := by
        intro a _
        refine (norm_iteratedFDeriv_smul_le (hgaS a) (hm a) x (n := j') (N := ∞) (by exact_mod_cast le_top)).trans ?_
        have hb : ∀ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ga a) x‖ *
            ‖iteratedFDeriv ℝ (j' - i) (m a) x‖ ≤ (j'.choose i : ℝ) * (K * B * M) := by
          intro i hi
          have hi' : i ≤ j' := by simpa [Nat.lt_succ_iff] using hi
          have h1 := hga_b a i hi'
          have h2 := hmb a (j' - i) (by omega)
          calc (j'.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ga a) x‖ * ‖iteratedFDeriv ℝ (j' - i) (m a) x‖
              = (j'.choose i : ℝ) * (‖iteratedFDeriv ℝ i (ga a) x‖ * ‖iteratedFDeriv ℝ (j' - i) (m a) x‖) := by ring
            _ ≤ (j'.choose i : ℝ) * (K * B * M) := by
              gcongr
        refine (Finset.sum_le_sum hb).trans ?_
        rw [← Finset.sum_mul]
        have hs : ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) = 2 ^ j' := by
          exact_mod_cast Nat.sum_range_choose j'
        rw [hs]
        have hpow : (2 : ℝ) ^ j' ≤ 8 := by
          calc (2 : ℝ) ^ j' ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 8 := by norm_num
        have : 0 ≤ K * B * M := by positivity
        nlinarith
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have : 0 ≤ K * M * B := by positivity
      nlinarith [le_max_right 1 (3 * 8 * K * M)]

end ACoreRR
end Approx
end EinsteinSmallDiameter
