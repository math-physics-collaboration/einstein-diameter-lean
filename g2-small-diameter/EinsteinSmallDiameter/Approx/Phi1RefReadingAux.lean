import EinsteinSmallDiameter.Approx.ShellReduceAux
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.G2.E7Basic
import EinsteinSmallDiameter.Existence.Pointwise

/-!
# Phi1RefReadingAux: scalar coordinate bounds give bounded jets of `Alt k`-valued maps

`alt_jb_of_coords k j`: there is a constant `K = K(k)` such that if every coordinate function
`x ↦ f x (e_{c 1}, …, e_{c k})` (`c : Fin k → Fin 7`, `e = E7.e` the standard basis) of an `Alt k`-valued map `f` is `Cʲ`
on an open set `U` with all derivatives of order `≤ j` bounded by `B` (`JB j U · B`), then `f` is `Cʲ` with jets bounded
by `K * B` (`JB j U f (K * B)`). With `ShellReduceAux7.holder_of_jets` this turns scalar coordinate bounds into
`holderENormOn j 0 U f ≤ ofReal ((j+3) K B)`. Proof: the evaluation on basis tuples is an injective linear map, so a
linear left inverse exists, and `f x = ∑_c f_c(x) • A_c` with constant forms `A_c`.
-/

open scoped ContDiff
open Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RRAux
open Existence ShellReduceAux

/-- values on basis tuples. -/
noncomputable def altEv (k : ℕ) : Alt k →ₗ[ℝ] ((Fin k → Fin 7) → ℝ) where
  toFun a0 := fun c => a0 (fun i => E7.e (c i))
  map_add' a b := by ext c; rfl
  map_smul' r a := by ext c; rfl

theorem altEv_inj (k : ℕ) : Function.Injective (altEv k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a0 ha0
  ext v
  have h1 : a0 v = ∑ r : Fin k → Fin 7, a0 (fun i => E7.coord (r i) (v i) • E7.e (r i)) := by
    conv_lhs => rw [show v = fun i => ∑ j, E7.coord j (v i) • E7.e j from by
      funext i; exact E7.eq_sum_e (v i)]
    exact a0.toMultilinearMap.map_sum (fun i j => E7.coord j (v i) • E7.e j)
  rw [h1]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h2 := congrFun ha0 r
  simp only [altEv, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h2
  have := a0.toMultilinearMap.map_smul_univ (fun i => E7.coord (r i) (v i)) (fun i => E7.e (r i))
  have h3 : a0 (fun i => E7.coord (r i) (v i) • E7.e (r i)) =
      (∏ i, E7.coord (r i) (v i)) • a0 (fun i => E7.e (r i)) := this
  rw [h3, h2]; simp

/-- Generic conversion: `Alt k`-valued maps with bounded scalar coordinates have bounded jets. -/
theorem alt_jb_of_coords (k j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set E7), IsOpen U → ∀ (f : E7 → Alt k) (B : ℝ),
    0 ≤ B → (∀ c : Fin k → Fin 7, JB j U (fun x ↦ f x (fun i ↦ E7.e (c i))) B) → JB j U f (K * B) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (altEv k) (LinearMap.ker_eq_bot.2 (altEv_inj k))
  set A : (Fin k → Fin 7) → Alt k := fun c ↦ L (Pi.single c 1) with hA
  refine ⟨∑ c, ‖A c‖, Finset.sum_nonneg fun c _ ↦ norm_nonneg _, fun U hU f B hB h ↦ ?_⟩
  have hf : ∀ x, f x = ∑ c, (f x (fun i ↦ E7.e (c i))) • A c := by
    intro x
    have h1 : altEv k (f x) = ∑ c, (f x (fun i ↦ E7.e (c i))) • (Pi.single c (1:ℝ) : (Fin k → Fin 7) → ℝ) := by
      ext c'
      simp [altEv, Finset.sum_apply, Pi.single_apply]
    calc f x = L (altEv k (f x)) := (by simpa using (LinearMap.congr_fun hL (f x)).symm)
      _ = _ := by rw [h1, map_sum]; simp [hA]
  have key : ∀ S : Finset (Fin k → Fin 7), JB j U (fun x ↦ ∑ c ∈ S, (f x (fun i ↦ E7.e (c i))) • A c)
      (∑ c ∈ S, ‖A c‖ * B) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (JB.const (n := j) U (0 : Alt k))
    | insert c S hc ih =>
      simp only [Finset.sum_insert hc]
      refine JB.add hU ?_ ih
      have := (h c).clm hU (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (A c))
      refine this.mono le_rfl ?_
      have hn : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (A c)‖ ≤ ‖A c‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t ↦ ?_
        simp [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right hn hB
  have := key Finset.univ
  have e : f = fun x ↦ ∑ c, (f x (fun i ↦ E7.e (c i))) • A c := funext hf
  rw [e]
  refine this.mono le_rfl (le_of_eq ?_)
  rw [Finset.sum_mul]

end Phi1RRAux
end Approx
end EinsteinSmallDiameter
