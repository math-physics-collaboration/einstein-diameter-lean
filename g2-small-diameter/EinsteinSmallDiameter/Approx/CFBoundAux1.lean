import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.Approx.BulkTorsionSmooth

/-!
# Frame derivatives of the potentials: calculus (helper of `CFBound.lean`)

* `Dop W l G`: iterated derivative along transported vector fields `W a` on a normed space `C`;
  `DIter_comp_intertwine`: if `Λ : E6 → C` intertwines the frame `Xf P a` with `W a`, then `DIter P l (G ∘ Λ) = Dop W l G ∘ Λ`.
* `wArr`, `fderiv_Xarr_frame`: on functions of the array coordinates `X_b(y)` the frame is
  `E₄ = ∂_{X⁴}, E₅ = ∂_{X⁵}, E₆ = ∂_z, E₁ = 0, E₂ = −2m̃X⁵∂_z, E₃ = −2m̃X⁴∂_z`.
* `cfb_dop_bound`: `ρ`-weighted bounds of `D^j G` pass to `Dop W l G` (orders `|l| ≤ 3`), for affine `W a` with
  `‖W a x‖ ≤ 1`, `‖D W a‖ ≤ ρ⁻¹`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD

/-- Iterated derivative along the vector fields `W a` (head of the list applied last). -/
noncomputable def Dop {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (W : Fin 6 → C → C) :
    List (Fin 6) → (C → ℝ) → C → ℝ
  | [], g => g
  | a :: l, g => fun c ↦ fderiv ℝ (Dop W l g) c (W a c)

theorem Dop_contDiffAt {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (W : Fin 6 → C → C)
    (hW : ∀ a, ContDiff ℝ ∞ (W a)) {U : Set C} (g : C → ℝ) (hg : ∀ c ∈ U, ContDiffAt ℝ ∞ g c) :
    ∀ l : List (Fin 6), ∀ c ∈ U, ContDiffAt ℝ ∞ (Dop W l g) c := by
  intro l
  induction l with
  | nil => exact hg
  | cons a l ih =>
    intro c hc
    exact ((ih c hc).fderiv_right (m := ∞) (by simp)).clm_apply (hW a).contDiffAt

section Step
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- Leibniz bound for one frame derivative. -/
theorem cfb_step_leibniz (G : C → ℝ) (W : C → C) (x : C) (hG : ContDiffAt ℝ ∞ G x)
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
theorem cfb_step_bound (G : C → ℝ) (W : C → C) (x : C) (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hG : ContDiffAt ℝ ∞ G x) (hW : ContDiff ℝ ∞ W) (h0 : ‖W x‖ ≤ τ)
    (h1 : ‖iteratedFDeriv ℝ 1 W x‖ ≤ τ * ρ⁻¹) (h2 : ∀ k : ℕ, iteratedFDeriv ℝ (k + 2) W x = 0)
    (n s : ℕ) (B : ℝ) (hn : n ≤ 2) (hB : 0 ≤ B)
    (hGd : ∀ j ≤ n + 1, ‖iteratedFDeriv ℝ j G x‖ ≤ B * ρ⁻¹ ^ (j + s)) :
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ G y (W y)) x‖ ≤ 3 * τ * B * ρ⁻¹ ^ (j + s + 1) := by
  intro j hj
  refine (cfb_step_leibniz G W x hG hW j).trans ?_
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hp : ∀ m : ℕ, 0 < ρ⁻¹ ^ m := fun m => pow_pos hρ' m
  have w0 : ∀ k : ℕ, ‖iteratedFDeriv ℝ (k + 2) W x‖ = 0 := fun k => by rw [h2 k]; simp
  have hj2 : j ≤ 2 := hj.trans hn
  have n0 : ‖iteratedFDeriv ℝ 0 W x‖ ≤ τ := by simpa using h0
  have n1 : ‖iteratedFDeriv ℝ 1 W x‖ ≤ τ * ρ⁻¹ := h1
  have hτB : 0 ≤ τ * B := mul_nonneg hτ hB
  interval_cases j
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_zero]
    have h := hGd 1 (by omega)
    calc ‖iteratedFDeriv ℝ (0 + 1) G x‖ * ‖iteratedFDeriv ℝ 0 W x‖ ≤ B * ρ⁻¹ ^ (1 + s) * τ :=
          mul_le_mul h n0 (norm_nonneg _) (by positivity)
      _ ≤ 3 * τ * B * ρ⁻¹ ^ (s + 1) := by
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

/-- Bound of the iterated frame derivative `D_{l}` at a point, from `ρ`-weighted bounds on the derivatives of `G`:
`‖D_l G x‖ ≤ (3τ)^{|l|} B ρ^{-(s+|l|)}`. -/
theorem cfb_dop_bound (W : Fin 6 → C → C) (x : C) (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hW : ∀ a, ContDiff ℝ ∞ (W a)) (h0 : ∀ a, ‖W a x‖ ≤ τ)
    (h1 : ∀ a, ‖iteratedFDeriv ℝ 1 (W a) x‖ ≤ τ * ρ⁻¹)
    (h2 : ∀ a (k : ℕ), iteratedFDeriv ℝ (k + 2) (W a) x = 0) :
    ∀ l : List (Fin 6), ∀ (G : C → ℝ) (n s : ℕ) (B : ℝ), ContDiffAt ℝ ∞ G x → 0 ≤ B → n + l.length ≤ 3 →
      (∀ j ≤ n + l.length, ‖iteratedFDeriv ℝ j G x‖ ≤ B * ρ⁻¹ ^ (j + s)) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (Dop W l G) x‖ ≤ (3 * τ) ^ l.length * B * ρ⁻¹ ^ (j + s + l.length) := by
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
    have hB' : 0 ≤ (3 * τ) ^ l.length * B := by positivity
    have := cfb_step_bound (Dop W l G) (W a) x ρ τ hρ hτ hc (hW a) (h0 a) (h1 a) (h2 a) n (s + l.length)
      ((3 * τ) ^ l.length * B) (by rw [hlen] at hn; omega) hB' (fun j hj => by
        have := hI j hj
        simpa [add_assoc] using this) j hj
    have e : Dop W (a :: l) G = fun y => fderiv ℝ (Dop W l G) y (W a y) := rfl
    rw [e, hlen]
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]
    ring_nf

end Step


/-- Intertwining of the frame: if `D Λ (E_a) = W_a ∘ Λ` then `DIter P l (G ∘ Λ) = Dop W l G ∘ Λ`. -/
theorem DIter_comp_intertwine (P : Params) {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (W : Fin 6 → C → C) (hW : ∀ a, ContDiff ℝ ∞ (W a)) (Λ : E6 → C) (hΛ : ContDiff ℝ ∞ Λ)
    (hint : ∀ a z, fderiv ℝ Λ z (Xf P a z) = W a (Λ z))
    {V : Set C} (hV : IsOpen V) (g : C → ℝ) (hg : ∀ c ∈ V, ContDiffAt ℝ ∞ g c) :
    ∀ l : List (Fin 6), ∀ z, Λ z ∈ V → DIter P l (g ∘ Λ) z = Dop W l g (Λ z) := by
  intro l
  induction l with
  | nil => intro z _; rfl
  | cons a l ih =>
    intro z hz
    have hev : DIter P l (g ∘ Λ) =ᶠ[nhds z] (Dop W l g) ∘ Λ := by
      have : Λ ⁻¹' V ∈ nhds z := hΛ.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hz)
      filter_upwards [this] with w hw using ih w hw
    have hd : DifferentiableAt ℝ (Dop W l g) (Λ z) :=
      (Dop_contDiffAt W hW g hg l (Λ z) hz).differentiableAt (by simp)
    show fderiv ℝ (DIter P l (g ∘ Λ)) z (Xf P a z) = fderiv ℝ (Dop W l g) (Λ z) (W a (Λ z))
    rw [hev.fderiv_eq, fderiv_comp z hd (hΛ.differentiable (by simp) z)]
    simp [hint]


theorem cfb_fderiv_apply_line {n : ℕ} (Λ : E6 → EuclideanSpace ℝ (Fin n)) (z v : E6)
    (hΛ : DifferentiableAt ℝ Λ z) (i : Fin n) (q : ℝ → ℝ) (d : ℝ) (hq : HasDerivAt q d 0)
    (hΛq : ∀ t : ℝ, Λ (z + t • v) i = q t) : (fderiv ℝ Λ z v) i = d := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have h2 : HasFDerivAt Λ (fderiv ℝ Λ z) (z + (0:ℝ) • v) := by simpa using hΛ.hasFDerivAt
  have h3 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (h2.comp_hasDerivAt (0:ℝ) h1)
  have h4 : (fun t : ℝ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Λ (z + t • v))) = q := by
    funext t; exact hΛq t
  have h3' : HasDerivAt (fun t : ℝ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Λ (z + t • v)))
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ((fderiv ℝ Λ z) v)) 0 := h3
  rw [h4] at h3'
  exact (hq.unique h3').symm

theorem cfb_hasDerivAt_line (z v : E6) (k : Fin 6) :
    HasDerivAt (fun t : ℝ => (z + t • v) k) (v k) 0 := by
  have : (fun t : ℝ => (z + t • v) k) = fun t => z k + t * v k := by funext t; simp
  rw [this]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v k)).const_add (z k)

/-- The frame vector fields transported to the transverse coordinates `X = X_b(y)` of an array. -/
noncomputable def wArr (P : Params) : Fin 6 → Assembly.Potentials.E3 → Assembly.Potentials.E3
  | 0 => fun _ ↦ 0
  | 1 => fun X ↦ (-2 * Scales.mt P * X 1) • (EuclideanSpace.single (2 : Fin 3) (1:ℝ))
  | 2 => fun X ↦ (-2 * Scales.mt P * X 0) • (EuclideanSpace.single (2 : Fin 3) (1:ℝ))
  | 3 => fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  | 4 => fun _ ↦ EuclideanSpace.single (1 : Fin 3) (1:ℝ)
  | 5 => fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1:ℝ)

theorem fderiv_Xarr_frame (P : Params) (a b : ℤ) (i : Fin 6) (z : E6) :
    fderiv ℝ (fun w : E6 => Xarr P a b (toE6.symm w)) z (Xf P i z) =
      wArr P i (Xarr P a b (toE6.symm z)) := by
  have hd : DifferentiableAt ℝ (fun w : E6 => Xarr P a b (toE6.symm w)) z :=
    ((contDiff_Xarr P a b).differentiable (by simp)) z
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hLT := P.LT_pos
  have hm : Scales.mt P = P.LT / (2 * P.L2 * P.L3) := rfl
  have hu := cfb_hasDerivAt_line z (Xf P i z)
  ext j
  fin_cases j
  · simp only [Fin.zero_eta]
    rw [cfb_fderiv_apply_line _ z (Xf P i z) hd 0 (fun t => P.L2 * ((z + t • Xf P i z) 3 - a))
      (P.L2 * (Xf P i z) 3) (by simpa using ((hu 3).sub_const (a:ℝ)).const_mul P.L2)
      (fun t => by simp [fa_Xarr0, toE6_symm_y4])]
    fin_cases i <;> simp [Xf, frameVec, wArr, hL2.ne', fa_Xarr0, toE6_symm_y4]
  · simp only [Fin.mk_one]
    rw [cfb_fderiv_apply_line _ z (Xf P i z) hd 1 (fun t => P.L3 * ((z + t • Xf P i z) 4 - b))
      (P.L3 * (Xf P i z) 4) (by simpa using ((hu 4).sub_const (b:ℝ)).const_mul P.L3)
      (fun t => by simp [fa_Xarr1, toE6_symm_y5])]
    fin_cases i <;> simp [Xf, frameVec, wArr, hL3.ne', fa_Xarr1, toE6_symm_y5]
  · simp only [Fin.reduceFinMk]
    rw [cfb_fderiv_apply_line _ z (Xf P i z) hd 2
      (fun t => P.LT * ((z + t • Xf P i z) 5 - (z + t • Xf P i z) 1 * ((z + t • Xf P i z) 4 - b)
        - (z + t • Xf P i z) 2 * ((z + t • Xf P i z) 3 - a)))
      (P.LT * ((Xf P i z) 5 - (Xf P i z) 1 * (z 4 - b) - z 1 * (Xf P i z) 4
        - (Xf P i z) 2 * (z 3 - a) - z 2 * (Xf P i z) 3))
      (by
        have := (((hu 5).sub ((hu 1).mul ((hu 4).sub_const (b:ℝ)))).sub ((hu 2).mul ((hu 3).sub_const (a:ℝ)))).const_mul P.LT
        convert this using 1
        have e0 : z + (0:ℝ) • Xf P i z = z := by simp
        simp only [e0]; ring)
      (fun t => by simp [fa_Xarr2, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6, toE6_symm_y2, toE6_symm_y3])]
    fin_cases i <;> simp [Xf, frameVec, wArr, hm, fa_Xarr0, fa_Xarr1, toE6_symm_y4, toE6_symm_y5]
    all_goals first | (right; ring; done) | (field_simp; done) | (field_simp; ring; done) | (left; exact hLT.ne')


end EinsteinSmallDiameter.Approx.BulkTorsion
