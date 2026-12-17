import EinsteinSmallDiameter.Approx.Gauge8ExtDefs

/-!
# Helper of `Gauge8ExtLeavesODE`: generic induction for the jets of `Θ` with `DΘ = Σ p_a ⊗ (w_a + M_aΘ)`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace ODEAux1

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem leib {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (B : (E →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] G)
    (hB : ∀ f v, ‖B f v‖ ≤ ‖f‖ * ‖v‖) {f : E → (E →L[ℝ] ℝ)} {g : E → V} {U : Set E} {x : E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hs : UniqueDiffOn ℝ U) (hx : x ∈ U) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun y => B (f y) (g y)) U x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
        ‖iteratedFDerivWithin ℝ (n - i) g U x‖ := by
  have hB1 : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one (fun f v => by simpa using hB f v)
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hs hx (n := n) (by exact_mod_cast le_top)
  refine h1.trans ?_
  have hnn : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
        ‖iteratedFDerivWithin ℝ (n - i) g U x‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

theorem step (c κ : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (k n : ℕ) (hn : n ≤ k) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (Θ : E → V) (p : Fin 6 → E → (E →L[ℝ] ℝ)) (w : Fin 6 → V) (M : Fin 6 → V →L[ℝ] V) (U : Set E) (L : ℝ)
    (hU : IsOpen U) (hL : 0 < L) (hΘ : ContDiffOn ℝ ∞ Θ U) (hp : ∀ a, ContDiffOn ℝ ∞ (p a) U)
    (hD : ∀ ξ ∈ U, fderiv ℝ Θ ξ = ∑ a : Fin 6, (p a ξ).smulRight (w a + M a (Θ ξ)))
    (hw : ∀ a, ∀ ξ ∈ U, ‖w a + M a (Θ ξ)‖ ≤ 1) (hM : ∀ a, ‖M a‖ ≤ κ / L)
    (hpb : ∀ a, ∀ m ≤ k, ∀ ξ ∈ U, ‖iteratedFDeriv ℝ m (p a) ξ‖ ≤ c * L ^ (-(m : ℤ)))
    (hprev : ∀ i, 1 ≤ i → i ≤ n → ∀ ξ ∈ U, ‖iteratedFDeriv ℝ i Θ ξ‖ ≤ C0 * L ^ (1 - (i : ℤ))) :
    ∀ ξ ∈ U, ‖iteratedFDeriv ℝ (n + 1) Θ ξ‖ ≤ 6 * c * max 1 (κ * C0) * 2 ^ n * L ^ (-(n : ℤ)) := by
  intro ξ hξ
  set A := max 1 (κ * C0) with hA
  have hAge : 1 ≤ A := le_max_left _ _
  have hAκ : κ * C0 ≤ A := le_max_right _ _
  have hcd : ∀ ξ ∈ U, ContDiffAt ℝ ∞ Θ ξ := fun ξ hξ => hΘ.contDiffAt (hU.mem_nhds hξ)
  have hpcd : ∀ a, ∀ ξ ∈ U, ContDiffAt ℝ ∞ (p a) ξ := fun a ξ hξ => (hp a).contDiffAt (hU.mem_nhds hξ)
  let q : Fin 6 → E → V := fun a ζ => w a + M a (Θ ζ)
  have hMΘ : ∀ a, ContDiffOn ℝ ∞ (fun ζ => M a (Θ ζ)) U := fun a => (M a).contDiff.comp_contDiffOn hΘ
  have hqU : ∀ a, ContDiffOn ℝ ∞ (q a) U := fun a => contDiffOn_const.add (hMΘ a)
  have hqcd : ∀ a, ∀ ξ ∈ U, ContDiffAt ℝ ∞ (q a) ξ := fun a ξ hξ => (hqU a).contDiffAt (hU.mem_nhds hξ)
  let B : (E →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] (E →L[ℝ] V) := StrongDual.smulRightL ℝ E V
  have hB : ∀ f v, ‖B f v‖ ≤ ‖f‖ * ‖v‖ := fun f v => by
    have : B f v = f.smulRight v := rfl
    rw [this, ContinuousLinearMap.norm_smulRight_apply]
  have hG : fderiv ℝ Θ =ᶠ[nhds ξ] fun ζ => ∑ a, B (p a ζ) (q a ζ) := by
    filter_upwards [hU.mem_nhds hξ] with ζ hζ
    rw [hD ζ hζ]; rfl
  have hconv : ∀ (f : E → ℝ) (i : ℕ), iteratedFDerivWithin ℝ i f U ξ = iteratedFDeriv ℝ i f ξ :=
    fun f i => iteratedFDerivWithin_of_isOpen i hU hξ
  have hconvV : ∀ (f : E → V) (i : ℕ), iteratedFDerivWithin ℝ i f U ξ = iteratedFDeriv ℝ i f ξ :=
    fun f i => iteratedFDerivWithin_of_isOpen i hU hξ
  have hconvE : ∀ (f : E → (E →L[ℝ] ℝ)) (i : ℕ), iteratedFDerivWithin ℝ i f U ξ = iteratedFDeriv ℝ i f ξ :=
    fun f i => iteratedFDerivWithin_of_isOpen i hU hξ
  have hconvEV : ∀ (f : E → (E →L[ℝ] V)) (i : ℕ), iteratedFDerivWithin ℝ i f U ξ = iteratedFDeriv ℝ i f ξ :=
    fun f i => iteratedFDerivWithin_of_isOpen i hU hξ
  have hq' : ∀ a, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (q a) ξ‖ ≤ A * L ^ (-(i : ℤ)) := by
    intro a i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [norm_iteratedFDeriv_zero]
      have := hw a ξ hξ
      simp only [q]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      linarith
    · have hsum : q a = (fun _ => w a) + (fun ζ => M a (Θ ζ)) := rfl
      have hcomp : ContDiffAt ℝ ∞ (fun ζ => M a (Θ ζ)) ξ := (hMΘ a).contDiffAt (hU.mem_nhds hξ)
      have e1 : iteratedFDeriv ℝ i (q a) ξ = iteratedFDeriv ℝ i (⇑(M a) ∘ Θ) ξ := by
        rw [hsum, iteratedFDeriv_add_apply contDiffAt_const (hcomp.of_le (by exact_mod_cast le_top)),
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
        rfl
      have hci : ContDiffAt ℝ (i : ℕ∞ω) Θ ξ := (hcd ξ hξ).of_le (by exact_mod_cast le_top)
      rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_left (M a) hci le_rfl]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      have h1 := hprev i hi0 (by omega) ξ hξ
      have hnn : 0 ≤ ‖iteratedFDeriv ℝ i Θ ξ‖ := norm_nonneg _
      have hz : L ^ (1 - (i : ℤ)) / L = L ^ (-(i : ℤ)) := by
        have : (-(i : ℤ)) = (1 - (i : ℤ)) - 1 := by ring
        rw [this, zpow_sub_one₀ hL.ne', div_eq_mul_inv]
      calc ‖M a‖ * ‖iteratedFDeriv ℝ i Θ ξ‖ ≤ (κ / L) * (C0 * L ^ (1 - (i : ℤ))) :=
            mul_le_mul (hM a) h1 hnn (by positivity)
        _ = κ * C0 * (L ^ (1 - (i : ℤ)) / L) := by ring
        _ = κ * C0 * L ^ (-(i : ℤ)) := by rw [hz]
        _ ≤ A * L ^ (-(i : ℤ)) := mul_le_mul_of_nonneg_right hAκ (by positivity)
  have hterm : ∀ a, ‖iteratedFDeriv ℝ n (fun ζ => B (p a ζ) (q a ζ)) ξ‖ ≤ c * A * 2 ^ n * L ^ (-(n : ℤ)) := by
    intro a
    have h1 := leib B hB (hp a) (hqU a) hU.uniqueDiffOn hξ n
    simp only [hconvEV, hconvE, hconvV] at h1
    refine h1.trans ?_
    have hsumle : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (p a) ξ‖ *
        ‖iteratedFDeriv ℝ (n - i) (q a) ξ‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (c * A * L ^ (-(n : ℤ))) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
      have h2 := hpb a j (by omega) ξ hξ
      have h3 := hq' a (n - j) (by omega)
      have hexp : (-(j : ℤ)) + (-((n - j : ℕ) : ℤ)) = -(n : ℤ) := by
        rw [Nat.cast_sub hjn]; ring
      have hch : (0 : ℝ) ≤ n.choose j := by positivity
      calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (p a) ξ‖ * ‖iteratedFDeriv ℝ (n - j) (q a) ξ‖
          ≤ (n.choose j : ℝ) * (c * L ^ (-(j : ℤ))) * (A * L ^ (-((n - j : ℕ) : ℤ))) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hch) h3 (norm_nonneg _) (by positivity)
        _ = (n.choose j : ℝ) * (c * A * (L ^ (-(j : ℤ)) * L ^ (-((n - j : ℕ) : ℤ)))) := by ring
        _ = (n.choose j : ℝ) * (c * A * L ^ (-(n : ℤ))) := by
            rw [← zpow_add₀ hL.ne', hexp]
    have hch : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (c * A * L ^ (-(n : ℤ))) =
        2 ^ n * (c * A * L ^ (-(n : ℤ))) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n
    calc _ ≤ _ := hsumle
      _ = 2 ^ n * (c * A * L ^ (-(n : ℤ))) := hch
      _ = c * A * 2 ^ n * L ^ (-(n : ℤ)) := by ring
  rw [← norm_iteratedFDeriv_fderiv, (hG.iteratedFDeriv ℝ n).self_of_nhds]
  have hcdt : ∀ a, ContDiffAt ℝ ∞ (fun ζ => B (p a ζ) (q a ζ)) ξ := fun a =>
    (hpcd a ξ hξ).smulRight (hqcd a ξ hξ)
  rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hcdt a).of_le (by exact_mod_cast le_top))]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : Fin 6, ‖iteratedFDeriv ℝ n (fun ζ => B (p a ζ) (q a ζ)) ξ‖
      ≤ ∑ _a : Fin 6, c * A * 2 ^ n * L ^ (-(n : ℤ)) := Finset.sum_le_sum (fun a _ => hterm a)
    _ = 6 * c * A * 2 ^ n * L ^ (-(n : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring

/-- The explicit sequence of constants. -/
noncomputable def Bseq (c κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (Bseq c κ n) (6 * c * max 1 (κ * Bseq c κ n) * 2 ^ n)

theorem Bseq_nonneg (c κ : ℝ) (n : ℕ) : 0 ≤ Bseq c κ n := by
  cases n with
  | zero => simp [Bseq]
  | succ n => exact le_max_of_le_left (by induction n with
      | zero => simp [Bseq]
      | succ m ih => exact le_max_of_le_left ih)

theorem Bseq_mono (c κ : ℝ) : Monotone (Bseq c κ) :=
  monotone_nat_of_le_succ (fun n => le_max_left _ _)

theorem main_aux (k : ℕ) (c κ : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (Θ : E → V) (p : Fin 6 → E → (E →L[ℝ] ℝ)) (w : Fin 6 → V) (M : Fin 6 → V →L[ℝ] V) (U : Set E) (L : ℝ)
    (hU : IsOpen U) (hL : 0 < L) (hΘ : ContDiffOn ℝ ∞ Θ U) (hp : ∀ a, ContDiffOn ℝ ∞ (p a) U)
    (hD : ∀ ξ ∈ U, fderiv ℝ Θ ξ = ∑ a : Fin 6, (p a ξ).smulRight (w a + M a (Θ ξ)))
    (hw : ∀ a, ∀ ξ ∈ U, ‖w a + M a (Θ ξ)‖ ≤ 1) (hM : ∀ a, ‖M a‖ ≤ κ / L)
    (hpb : ∀ a, ∀ m ≤ k, ∀ ξ ∈ U, ‖iteratedFDeriv ℝ m (p a) ξ‖ ≤ c * L ^ (-(m : ℤ))) :
    ∀ n, n ≤ k + 1 → ∀ i, 1 ≤ i → i ≤ n → ∀ ξ ∈ U,
      ‖iteratedFDeriv ℝ i Θ ξ‖ ≤ Bseq c κ n * L ^ (1 - (i : ℤ)) := by
  intro n
  induction n with
  | zero => intro _ i h1 h2; omega
  | succ n ih =>
    intro hn i h1 h2 ξ hξ
    have hih := ih (by omega)
    by_cases hi : i ≤ n
    · refine (hih i h1 hi ξ hξ).trans ?_
      exact mul_le_mul_of_nonneg_right (Bseq_mono c κ (Nat.le_succ n)) (by positivity)
    · have hin : i = n + 1 := by omega
      subst hin
      have hs := step c κ hc hκ k n (by omega) (Bseq c κ n) (Bseq_nonneg c κ n) Θ p w M U L hU hL hΘ hp hD hw hM hpb
        hih ξ hξ
      refine hs.trans ?_
      have e : (1 - ((n + 1 : ℕ) : ℤ)) = -(n : ℤ) := by push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem frame_ode_jets_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) (c κ : ℝ) (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : EndDefs.NX → V) (p : Fin 6 → EndDefs.NX → (EndDefs.NX →L[ℝ] ℝ))
    (w : Fin 6 → V) (M : Fin 6 → V →L[ℝ] V) (U : Set EndDefs.NX) (L : ℝ), IsOpen U → 0 < L →
    ContDiffOn ℝ ∞ Θ U → (∀ a, ContDiffOn ℝ ∞ (p a) U) →
    (∀ ξ ∈ U, fderiv ℝ Θ ξ = ∑ a : Fin 6, (p a ξ).smulRight (w a + M a (Θ ξ))) →
    (∀ a, ∀ ξ ∈ U, ‖w a + M a (Θ ξ)‖ ≤ 1) → (∀ a, ‖M a‖ ≤ κ / L) →
    (∀ a, ∀ m ≤ k, ∀ ξ ∈ U, ‖iteratedFDeriv ℝ m (p a) ξ‖ ≤ c * L ^ (-(m : ℤ))) →
    ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → ∀ ξ ∈ U, ‖iteratedFDeriv ℝ m Θ ξ‖ ≤ C * L ^ (1 - (m : ℤ)) := by
  refine ⟨Bseq c κ (k + 1), Bseq_nonneg c κ _, ?_⟩
  intro Θ p w M U L hU hL hΘ hp hD hw hM hpb m hm1 hmk ξ hξ
  have h := main_aux k c κ hc hκ Θ p w M U L hU hL hΘ hp hD hw hM hpb (k + 1) le_rfl m hm1 hmk ξ hξ
  exact h

end ODEAux1
end GaugeExtX
end Approx
end EinsteinSmallDiameter
