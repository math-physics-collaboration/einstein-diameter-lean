import EinsteinSmallDiameter.Approx.CFBoundAux7

/-!
# Order-4 frame-derivative calculus (copy of the `Step` section of `CFBoundAux1`, `n ≤ 3`, constant `4τ`)
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.Jet3
open Construction Existence Nil Curv Curv.CS Curv.CD
open EinsteinSmallDiameter.Approx.BulkTorsion

section Step
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- Leibniz bound for one frame derivative. -/
theorem cfb_step_leibniz_j3 (G : C → ℝ) (W : C → C) (x : C) (hG : ContDiffAt ℝ ∞ G x)
    (hW : ContDiff ℝ ∞ W) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ G y (W y)) x‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ (i + 1) G x‖ *
        ‖iteratedFDeriv ℝ (j - i) W x‖ := by
  have hG' : ContDiffAt ℝ ((j + 1 : ℕ) : ℕ∞ω) G x := hG.of_le (by exact_mod_cast le_top)
  obtain ⟨U, hUx, hU, hGU⟩ : ∃ U : Set C, x ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞ω) G U := by
    have hev := hG'.eventually (by exact_mod_cast (ENat.coe_ne_top (j+1)))
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hev
    exact ⟨V, hxV, hV, fun y hy => (hVU hy).contDiffWithinAt⟩
  have hf : ContDiffOn ℝ (j : ℕ∞ω) (fderiv ℝ G) U :=
    hGU.fderiv_of_isOpen hU (by push_cast; exact le_rfl)
  have key := norm_iteratedFDerivWithin_clm_apply (𝕜 := ℝ) (f := fderiv ℝ G) (g := W) (s := U) (x := x)
    (N := (j : ℕ∞ω)) (n := j) hf (hW.of_le (by exact_mod_cast le_top)).contDiffOn hU.uniqueDiffOn hUx le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hU hUx] at key
  have e : ∀ i, iteratedFDerivWithin ℝ i (fderiv ℝ G) U x = iteratedFDeriv ℝ i (fderiv ℝ G) x := fun i =>
    iteratedFDerivWithin_of_isOpen _ hU hUx
  have e2 : ∀ i, iteratedFDerivWithin ℝ i W U x = iteratedFDeriv ℝ i W x := fun i =>
    iteratedFDerivWithin_of_isOpen _ hU hUx
  simp only [e, e2, norm_iteratedFDeriv_fderiv] at key
  exact key


/-- One step of the bound: `ρ`-weighted derivative bounds pass from `G` to `D_W G`
(`W` affine with `‖W x‖ ≤ τ`, `‖D W‖ ≤ τ ρ⁻¹`). -/
theorem cfb_step_bound_j3 (G : C → ℝ) (W : C → C) (x : C) (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hG : ContDiffAt ℝ ∞ G x) (hW : ContDiff ℝ ∞ W) (h0 : ‖W x‖ ≤ τ)
    (h1 : ‖iteratedFDeriv ℝ 1 W x‖ ≤ τ * ρ⁻¹) (h2 : ∀ k : ℕ, iteratedFDeriv ℝ (k + 2) W x = 0)
    (n s : ℕ) (B : ℝ) (hn : n ≤ 3) (hB : 0 ≤ B)
    (hGd : ∀ j ≤ n + 1, ‖iteratedFDeriv ℝ j G x‖ ≤ B * ρ⁻¹ ^ (j + s)) :
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ G y (W y)) x‖ ≤ 4 * τ * B * ρ⁻¹ ^ (j + s + 1) := by
  intro j hj
  refine (cfb_step_leibniz_j3 G W x hG hW j).trans ?_
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hp : ∀ m : ℕ, 0 < ρ⁻¹ ^ m := fun m => pow_pos hρ' m
  have w0 : ∀ k : ℕ, ‖iteratedFDeriv ℝ (k + 2) W x‖ = 0 := fun k => by rw [h2 k]; simp
  have hj2 : j ≤ 3 := hj.trans hn
  have n0 : ‖iteratedFDeriv ℝ 0 W x‖ ≤ τ := by simpa using h0
  have n1 : ‖iteratedFDeriv ℝ 1 W x‖ ≤ τ * ρ⁻¹ := h1
  have hτB : 0 ≤ τ * B := mul_nonneg hτ hB
  interval_cases j
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_zero]
    have h := hGd 1 (by omega)
    calc ‖iteratedFDeriv ℝ (0 + 1) G x‖ * ‖iteratedFDeriv ℝ 0 W x‖ ≤ B * ρ⁻¹ ^ (1 + s) * τ :=
          mul_le_mul h n0 (norm_nonneg _) (by positivity)
      _ ≤ 4 * τ * B * ρ⁻¹ ^ (s + 1) := by
          have : ρ⁻¹ ^ (1 + s) = ρ⁻¹ ^ (s + 1) := by ring_nf
          rw [this]; nlinarith [mul_nonneg hτB (hp (s + 1)).le]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.sub_self, Nat.reduceSub]
    have ha := hGd 1 (by omega)
    have hb := hGd 2 (by omega)
    have t1 : ‖iteratedFDeriv ℝ (0 + 1) G x‖ * ‖iteratedFDeriv ℝ 1 W x‖ ≤ B * ρ⁻¹ ^ (1 + s) * (τ * ρ⁻¹) :=
      mul_le_mul ha n1 (norm_nonneg _) (by positivity)
    have t2 : ‖iteratedFDeriv ℝ (1 + 1) G x‖ * ‖iteratedFDeriv ℝ 0 W x‖ ≤ B * ρ⁻¹ ^ (2 + s) * τ :=
      mul_le_mul hb n0 (norm_nonneg _) (by positivity)
    have q1 : ρ⁻¹ ^ (1 + s) * ρ⁻¹ = ρ⁻¹ ^ (1 + s + 1) := by rw [pow_succ]
    have q2 : ρ⁻¹ ^ (2 + s) = ρ⁻¹ ^ (1 + s + 1) := by ring_nf
    have := hp (1 + s + 1)
    nlinarith [mul_nonneg hτB this.le]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Nat.reduceSub,
      Nat.reduceAdd, norm_iteratedFDeriv_zero]
    have w2 : ‖iteratedFDeriv ℝ 2 W x‖ = 0 := by simpa using w0 0
    have hb2 : ‖iteratedFDeriv ℝ 2 G x‖ ≤ B * ρ⁻¹ ^ (2 + s) := hGd 2 (by omega)
    have hb3 : ‖iteratedFDeriv ℝ 3 G x‖ ≤ B * ρ⁻¹ ^ (3 + s) := hGd 3 (by omega)
    have t1 : ‖iteratedFDeriv ℝ 2 G x‖ * ‖iteratedFDeriv ℝ 1 W x‖ ≤ B * ρ⁻¹ ^ (2 + s) * (τ * ρ⁻¹) :=
      mul_le_mul hb2 n1 (norm_nonneg _) (by positivity)
    have t2 : ‖iteratedFDeriv ℝ 3 G x‖ * ‖W x‖ ≤ B * ρ⁻¹ ^ (3 + s) * τ :=
      mul_le_mul hb3 h0 (norm_nonneg _) (by positivity)
    have q1 : ρ⁻¹ ^ (2 + s) * ρ⁻¹ = ρ⁻¹ ^ (2 + s + 1) := by rw [pow_succ]
    have q2 : ρ⁻¹ ^ (3 + s) = ρ⁻¹ ^ (2 + s + 1) := by ring_nf
    have := hp (2 + s + 1)
    rw [w2]
    nlinarith [mul_nonneg hτB this.le]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Nat.reduceSub,
      Nat.reduceAdd, norm_iteratedFDeriv_zero]
    have w2 : ‖iteratedFDeriv ℝ 2 W x‖ = 0 := by simpa using w0 0
    have w3 : ‖iteratedFDeriv ℝ 3 W x‖ = 0 := by simpa using w0 1
    have hb3 : ‖iteratedFDeriv ℝ 3 G x‖ ≤ B * ρ⁻¹ ^ (3 + s) := hGd 3 (by omega)
    have hb4 : ‖iteratedFDeriv ℝ 4 G x‖ ≤ B * ρ⁻¹ ^ (4 + s) := hGd 4 (by omega)
    have t1 : ‖iteratedFDeriv ℝ 3 G x‖ * ‖iteratedFDeriv ℝ 1 W x‖ ≤ B * ρ⁻¹ ^ (3 + s) * (τ * ρ⁻¹) :=
      mul_le_mul hb3 n1 (norm_nonneg _) (by positivity)
    have t2 : ‖iteratedFDeriv ℝ 4 G x‖ * ‖W x‖ ≤ B * ρ⁻¹ ^ (4 + s) * τ :=
      mul_le_mul hb4 h0 (norm_nonneg _) (by positivity)
    have q1 : ρ⁻¹ ^ (3 + s) * ρ⁻¹ = ρ⁻¹ ^ (3 + s + 1) := by rw [pow_succ]
    have q2 : ρ⁻¹ ^ (4 + s) = ρ⁻¹ ^ (3 + s + 1) := by ring_nf
    have := hp (3 + s + 1)
    rw [w2, w3]
    nlinarith [mul_nonneg hτB this.le]

/-- Bound of the iterated frame derivative `D_{l}` at a point, from `ρ`-weighted bounds on the derivatives of `G`:
`‖D_l G x‖ ≤ (3τ)^{|l|} B ρ^{-(s+|l|)}`. -/
theorem cfb_dop_bound_j3 (W : Fin 6 → C → C) (x : C) (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hW : ∀ a, ContDiff ℝ ∞ (W a)) (h0 : ∀ a, ‖W a x‖ ≤ τ)
    (h1 : ∀ a, ‖iteratedFDeriv ℝ 1 (W a) x‖ ≤ τ * ρ⁻¹)
    (h2 : ∀ a (k : ℕ), iteratedFDeriv ℝ (k + 2) (W a) x = 0) :
    ∀ l : List (Fin 6), ∀ (G : C → ℝ) (n s : ℕ) (B : ℝ), ContDiffAt ℝ ∞ G x → 0 ≤ B → n + l.length ≤ 4 →
      (∀ j ≤ n + l.length, ‖iteratedFDeriv ℝ j G x‖ ≤ B * ρ⁻¹ ^ (j + s)) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (Dop W l G) x‖ ≤ (4 * τ) ^ l.length * B * ρ⁻¹ ^ (j + s + l.length) := by
  intro l
  induction l with
  | nil =>
    intro G n s B _ _ _ hG j hj
    have := hG j (by simpa using hj)
    simpa [Dop] using this
  | cons a l ih =>
    intro G n s B hGc hB hn hG j hj
    have hlen : (a :: l).length = l.length + 1 := rfl
    have hI := ih G (n + 1) s B hGc hB (by rw [hlen] at hn; omega)
      (fun j hj => hG j (by rw [hlen]; omega))
    have hc : ContDiffAt ℝ ∞ (Dop W l G) x :=
      Dop_contDiffAt W hW (U := {x}) G (fun c hc => by rw [Set.mem_singleton_iff.1 hc]; exact hGc) l x rfl
    have hB' : 0 ≤ (4 * τ) ^ l.length * B := by positivity
    have := cfb_step_bound_j3 (Dop W l G) (W a) x ρ τ hρ hτ hc (hW a) (h0 a) (h1 a) (h2 a) n (s + l.length)
      ((4 * τ) ^ l.length * B) (by rw [hlen] at hn; omega) hB' (fun j hj => by
        have := hI j hj
        simpa [add_assoc] using this) j hj
    have e : Dop W (a :: l) G = fun y => fderiv ℝ (Dop W l G) y (W a y) := rfl
    rw [e, hlen]
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]
    ring_nf

end Step

end EinsteinSmallDiameter.Approx.Jet3
