import EinsteinSmallDiameter.Approx.ShellReduceAux5

/-!
# `isometry_transfer'` (helper for `ShellReduce.lean`)

Assembly: the coordinate transfer lemma `ShellReduceAux.ode_jets` applied to the metric components of two positive
`C³` readings related by `τ^*ω₂ = ω₁`.
-/

open scoped ContDiff RealInnerProductSpace
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux6

open Existence Assembly ShellReduceAux ShellReduceAux5 Existence.AtlasPartsAux5

/-- All the hypotheses of `isometry_transfer'` (for a fixed `A`), bundled. -/
structure TD (A : ℝ) where
  U : Set E7
  ω₁ : E7 → Alt 3
  ω₂ : E7 → Alt 3
  τ : E7 → E7
  hU : IsOpen U
  hUb : U ⊆ ball (0 : E7) 1
  h1 : ContDiffOn ℝ 3 ω₁ (ball (0 : E7) 1)
  h2 : ContDiffOn ℝ 3 ω₂ (ball (0 : E7) 1)
  hA1 : holderENormOn 3 0 (ball (0 : E7) 1) ω₁ ≤ ENNReal.ofReal A
  hA2 : holderENormOn 3 0 (ball (0 : E7) 1) ω₂ ≤ ENNReal.ofReal A
  hp1 : ∀ p ∈ ball (0 : E7) 1, IsPositive (ω₁ p) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₁ p) v‖ ^ 2
  hp2 : ∀ p ∈ ball (0 : E7) 1, IsPositive (ω₂ p) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ p) v‖ ^ 2
  hτ : ContDiffOn ℝ ∞ τ U
  hmaps : Set.MapsTo τ U (ball (0 : E7) 1)
  heq : ∀ p ∈ U, pullAlt (fderiv ℝ τ p) (ω₂ (τ p)) = ω₁ p

variable {A : ℝ}

theorem TD.gram (θ : TD A) {x : E7} (hx : x ∈ θ.U) (u v : E7) :
    formInner (θ.ω₁ x) u v =
      formInner (θ.ω₂ (θ.τ x)) (fderiv ℝ θ.τ x u) (fderiv ℝ θ.τ x v) := by
  have hpos1 := (θ.hp1 x (θ.hUb hx)).1
  have heq := θ.heq x hx
  have hinj : Function.Injective (fderiv ℝ θ.τ x) :=
    pullAlt_pos_inj (W := θ.ω₂ (θ.τ x)) (by rw [heq]; exact hpos1)
  rw [← heq]
  exact formInner_pull_inj (θ.hp2 _ (θ.hmaps hx)).1 hinj u v

theorem TD.Tbound (θ : TD A) (hA : 0 < A) {x : E7} (hx : x ∈ θ.U) (u : E7) :
    ‖fderiv ℝ θ.τ x u‖ ^ 2 ≤ A ^ 5 * ‖u‖ ^ 2 := by
  have hg := θ.gram hx u u
  rw [formInner_apply, formInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hg
  have hn : ‖θ.ω₁ x‖ ≤ A := (jb_of_holder hA.le θ.h1 θ.hA1).norm0 (θ.hUb hx)
  have hup := apa5_frame_upper (θ.hp1 x (θ.hUb hx)).1 hA hn (θ.hp1 x (θ.hUb hx)).2 u
  have hlow := (θ.hp2 _ (θ.hmaps hx)).2 (fderiv ℝ θ.τ x u)
  have h3 : A⁻¹ * ‖fderiv ℝ θ.τ x u‖ ^ 2 ≤ A ^ 4 * ‖u‖ ^ 2 := by linarith
  have h4 : ‖fderiv ℝ θ.τ x u‖ ^ 2 = A * (A⁻¹ * ‖fderiv ℝ θ.τ x u‖ ^ 2) := by field_simp
  rw [h4]
  calc A * (A⁻¹ * ‖fderiv ℝ θ.τ x u‖ ^ 2) ≤ A * (A ^ 4 * ‖u‖ ^ 2) := by gcongr
    _ = A ^ 5 * ‖u‖ ^ 2 := by ring


theorem TD.H1 (θ : TD A) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E7) {x : E7} (hx : x ∈ θ.U) (i j : ι) :
    gO (b i) (b j) (θ.ω₁ x) =
      ∑ a, ∑ d, gO (b a) (b d) (θ.ω₂ (θ.τ x)) * Tc b θ.τ a i x * Tc b θ.τ d j x := by
  have hτd : DifferentiableAt ℝ θ.τ x :=
    ((θ.hτ.contDiffAt (θ.hU.mem_nhds hx)).differentiableAt (by simp))
  have hexp : ∀ i, fderiv ℝ θ.τ x (b i) = ∑ a, Tc b θ.τ a i x • b a := by
    intro i
    rw [← b.sum_repr' (fderiv ℝ θ.τ x (b i))]
    refine Finset.sum_congr (by simp) fun a _ ↦ ?_
    rw [Tc_eq hτd, real_inner_comm]
  have key : ∀ (F : E7 →L[ℝ] E7 →L[ℝ] ℝ) (α β : ι → ℝ),
      F (∑ a, α a • b a) (∑ d, β d • b d) = ∑ a, ∑ d, F (b a) (b d) * α a * β d := by
    intro F α β
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  unfold gO
  rw [θ.gram hx, hexp i, hexp j, key]

theorem isometry_transfer_pos (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ θ : TD A, ∀ j, 1 ≤ j → j ≤ 4 → ∀ p ∈ θ.U, ‖iteratedFDeriv ℝ j θ.τ p‖ ≤ C := by
  classical
  set b := stdOrthonormalBasis ℝ E7 with hb
  set Ck := max A (A ^ 4) with hCk
  have hCkpos : 0 < Ck := lt_max_of_lt_left hA
  have hK : IsCompact (apa5Adm Ck) := isCompact_admissible Ck
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hKP : apa5Adm Ck ⊆ {w : Alt 3 | IsPositive w} := fun w hw ↦ hw.1
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := by simp
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have hgO : ∀ u v, ContDiffOn ℝ 3 (gO u v) {w : Alt 3 | IsPositive w} := fun u v w hw ↦
    ((contDiffAt_gO u v hw).of_le h3).contDiffWithinAt
  have hnO : ∀ u v, ContDiffOn ℝ 2 (nO u v) {w : Alt 3 | IsPositive w} := fun u v w hw ↦
    ((contDiffAt_nO u v hw).of_le h2).contDiffWithinAt
  choose Cg hCg0 hCg using fun i j ↦ exists_jet_bound hP (hgO (b i) (b j)) hK hKP
  choose Cn hCn0 hCn using fun i j ↦ exists_jet_bound hP (hnO (b i) (b j)) hK hKP
  set CG := ∑ i, ∑ j, Cg i j with hCG
  set CN := ∑ i, ∑ j, Cn i j with hCN
  have hCG0 : 0 ≤ CG := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCg0 i j
  have hCN0 : 0 ≤ CN := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCn0 i j
  have hadm : ∀ (om : E7 → Alt 3), (∀ p ∈ ball (0 : E7) 1, IsPositive (om p) ∧
      ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (om p) v‖ ^ 2) → JB 3 (ball (0 : E7) 1) om A →
      ∀ x ∈ ball (0 : E7) 1, om x ∈ apa5Adm Ck := fun om hp hjb x hx ↦
    apa5_adm_of_lower (hp x hx).1 hA (hjb.norm0 hx) (hp x hx).2
  have jb1 : ∀ θ : TD A, JB 3 (ball (0 : E7) 1) θ.ω₁ A := fun θ ↦ jb_of_holder hA.le θ.h1 θ.hA1
  have jb2 : ∀ θ : TD A, JB 3 (ball (0 : E7) 1) θ.ω₂ A := fun θ ↦ jb_of_holder hA.le θ.h2 θ.hA2
  set M3 := (3 : ℕ).factorial * CG * (max A 1) ^ 3 with hM3
  set M2 := (2 : ℕ).factorial * CN * (max A 1) ^ 2 with hM2
  have hM3n : 0 ≤ M3 := by positivity
  have hM2n : 0 ≤ M2 := by positivity
  set cc := M3 + M2 + 1 + A ^ 5 with hcc
  have hcc0 : 0 ≤ cc := by positivity
  have hg1 : ∀ (θ : TD A) i j, JB 3 θ.U (fun x ↦ gO (b i) (b j) (θ.ω₁ x)) cc := by
    intro θ i j
    have := JB.comp θ.hU hP (hgO (b i) (b j)) ((jb1 θ).subset θ.hUb θ.hU isOpen_ball)
      (fun x hx ↦ (θ.hp1 x (θ.hUb hx)).1) hCG0
      (fun x hx k hk ↦ (hCg i j _ (hadm θ.ω₁ θ.hp1 (jb1 θ) x (θ.hUb hx)) k hk).trans
        (le_sum_sum Cg hCg0 i j))
    exact this.mono le_rfl (by simp only [hcc]; nlinarith [sq_nonneg A, pow_nonneg hA.le 5])
  have hg2 : ∀ (θ : TD A) a d, JB 3 (ball (0 : E7) 1) (fun y ↦ gO (b a) (b d) (θ.ω₂ y)) cc := by
    intro θ a d
    have := JB.comp isOpen_ball hP (hgO (b a) (b d)) (jb2 θ)
      (fun x hx ↦ (θ.hp2 x hx).1) hCG0
      (fun x hx k hk ↦ (hCg a d _ (hadm θ.ω₂ θ.hp2 (jb2 θ) x hx) k hk).trans (le_sum_sum Cg hCg0 a d))
    exact this.mono le_rfl (by simp only [hcc]; nlinarith [sq_nonneg A, pow_nonneg hA.le 5])
  have hn1 : ∀ (θ : TD A) i j, JB 2 θ.U (fun x ↦ nO (b i) (b j) (θ.ω₁ x)) cc := by
    intro θ i j
    have := JB.comp θ.hU hP (hnO (b i) (b j))
      (((jb1 θ).subset θ.hUb θ.hU isOpen_ball).mono (by norm_num) le_rfl)
      (fun x hx ↦ (θ.hp1 x (θ.hUb hx)).1) hCN0
      (fun x hx k hk ↦ (hCn i j _ (hadm θ.ω₁ θ.hp1 (jb1 θ) x (θ.hUb hx)) k (hk.trans (by norm_num))).trans
        (le_sum_sum Cn hCn0 i j))
    exact this.mono le_rfl (by simp only [hcc]; nlinarith [sq_nonneg A, pow_nonneg hA.le 5])
  have hτ0 : ∀ θ : TD A, ∀ x ∈ θ.U, ∀ a, |inner ℝ (b a) (θ.τ x)| ≤ cc := by
    intro θ x hx a
    have h1 : ‖θ.τ x‖ < 1 := by simpa using θ.hmaps hx
    calc |inner ℝ (b a) (θ.τ x)| ≤ ‖b a‖ * ‖θ.τ x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 := by rw [b.orthonormal.1 a]; linarith [norm_nonneg (θ.τ x)]
      _ ≤ cc := by simp only [hcc]; nlinarith [pow_nonneg hA.le 5]
  have hT0 : ∀ θ : TD A, ∀ x ∈ θ.U, ∀ a i, |Tc b θ.τ a i x| ≤ cc := by
    intro θ x hx a i
    have hτd : DifferentiableAt ℝ θ.τ x :=
      ((θ.hτ.contDiffAt (θ.hU.mem_nhds hx)).differentiableAt (by simp))
    rw [Tc_eq hτd]
    have h1 : ‖fderiv ℝ θ.τ x (b i)‖ ^ 2 ≤ A ^ 5 := by
      have := θ.Tbound hA hx (b i)
      rwa [b.orthonormal.1 i, one_pow, mul_one] at this
    have h2 : ‖fderiv ℝ θ.τ x (b i)‖ ≤ 1 + A ^ 5 := by
      by_cases hle : ‖fderiv ℝ θ.τ x (b i)‖ ≤ 1
      · linarith [pow_nonneg hA.le 5]
      · push Not at hle
        nlinarith [norm_nonneg (fderiv ℝ θ.τ x (b i))]
    calc |inner ℝ (b a) (fderiv ℝ θ.τ x (b i))| ≤ ‖b a‖ * ‖fderiv ℝ θ.τ x (b i)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 + A ^ 5 := by rw [b.orthonormal.1 a, one_mul]; exact h2
      _ ≤ cc := by simp only [hcc]; nlinarith
  obtain ⟨C0, hC00, hJ⟩ := ode_jets (Θ := TD A) b (s := fun θ ↦ θ.U) (t := fun _ ↦ ball (0 : E7) 1)
    (fun θ ↦ θ.hU) (fun _ ↦ isOpen_ball) (τ := fun θ ↦ θ.τ) (fun θ ↦ θ.hτ) (fun θ ↦ θ.hmaps)
    (g1 := fun θ i j x ↦ gO (b i) (b j) (θ.ω₁ x)) (g2 := fun θ a d y ↦ gO (b a) (b d) (θ.ω₂ y))
    (n := fun θ i j x ↦ nO (b i) (b j) (θ.ω₁ x)) (c := cc) hcc0 hg1 hg2 hn1
    (fun θ a d y ↦ gO_symm _ _ _) (fun θ x hx i j ↦ θ.H1 b hx i j)
    (fun θ x hx j l ↦ sum_gO_nO b _ j l) hτ0 hT0
  refine ⟨∑ _a : Fin (Module.finrank ℝ E7), C0, fun θ j hj1 hj4 p hp ↦ ?_⟩
  have := JB.of_components θ.hU b (f := θ.τ) (c := fun _ ↦ C0) (fun _ ↦ hC00) (fun a ↦ hJ θ a)
  exact this.2 j hj4 p hp

/-- `isometry_transfer'` (statement of `ShellReduce.lean`), with a proof. -/
theorem isometry_transfer_main (A : ℝ) : ∃ C : ℝ, ∀ (U : Set E7) (ω₁ ω₂ : E7 → Alt 3) (τ : E7 → E7),
    IsOpen U → U ⊆ ball 0 1 → ContDiffOn ℝ 3 ω₁ (ball 0 1) → ContDiffOn ℝ 3 ω₂ (ball 0 1) →
    holderENormOn 3 0 (ball 0 1) ω₁ ≤ ENNReal.ofReal A →
    holderENormOn 3 0 (ball 0 1) ω₂ ≤ ENNReal.ofReal A →
    (∀ p ∈ ball (0 : E7) 1, IsPositive (ω₁ p) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₁ p) v‖ ^ 2) →
    (∀ p ∈ ball (0 : E7) 1, IsPositive (ω₂ p) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ p) v‖ ^ 2) →
    ContDiffOn ℝ ∞ τ U → Set.MapsTo τ U (ball 0 1) →
    (∀ p ∈ U, pullAlt (fderiv ℝ τ p) (ω₂ (τ p)) = ω₁ p) →
    ∀ j, 1 ≤ j → j ≤ 4 → ∀ p ∈ U, ‖iteratedFDeriv ℝ j τ p‖ ≤ C := by
  by_cases hA : 0 < A
  · obtain ⟨C, hC⟩ := isometry_transfer_pos A hA
    exact ⟨C, fun U ω₁ ω₂ τ hU hUb h1 h2 hA1 hA2 hp1 hp2 hτ hmaps heq j hj1 hj4 p hp ↦
      hC ⟨U, ω₁, ω₂, τ, hU, hUb, h1, h2, hA1, hA2, hp1, hp2, hτ, hmaps, heq⟩ j hj1 hj4 p hp⟩
  · refine ⟨0, fun U ω₁ ω₂ τ hU hUb h1 h2 hA1 hA2 hp1 hp2 hτ hmaps heq j hj1 hj4 p hp ↦ ?_⟩
    exfalso
    have hpb : p ∈ ball (0 : E7) 1 := hUb hp
    have h0 : ‖iteratedFDeriv ℝ 0 ω₁ p‖ₑ ≤ 0 := by
      have := (AtlasPartsAux4.apa4_it_le 3 0 (s := ball (0 : E7) 1) ω₁ (j := 0) (by norm_num) hpb).trans hA1
      rwa [ENNReal.ofReal_of_nonpos (not_lt.1 hA)] at this
    have h00 : ω₁ p = 0 := by
      have h1 : ‖iteratedFDeriv ℝ 0 ω₁ p‖ = 0 := by
        rw [← ofReal_norm_eq_enorm] at h0
        have := ENNReal.ofReal_eq_zero.1 (le_antisymm h0 zero_le)
        exact le_antisymm this (norm_nonneg _)
      rw [norm_iteratedFDeriv_zero] at h1
      exact norm_eq_zero.1 h1
    exact pos_ne_zero (hp1 p hpb).1 h00

end ShellReduceAux6
end Approx
end EinsteinSmallDiameter
