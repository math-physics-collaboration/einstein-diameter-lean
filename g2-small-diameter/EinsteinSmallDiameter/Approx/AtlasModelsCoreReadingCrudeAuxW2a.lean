import EinsteinSmallDiameter.Approx.AtlasModelsCoreAtlasAux1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux1

/-! Helpers for CA1b, CA1d: slot-wise composition on multilinear maps. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW2

open Construction Existence Nil CoreReadingA1

abbrev MM (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => E7) ℝ

/-- The slot-`i` substitution of `B`. -/
noncomputable def slotC {k : ℕ} (i : Fin k) (B : E7 →L[ℝ] E7) : Fin k → E7 →L[ℝ] E7 :=
  Function.update (fun _ => ContinuousLinearMap.id ℝ E7) i B

theorem slot_apply {k : ℕ} (i : Fin k) (B : E7 →L[ℝ] E7) (f : MM k) (x : Fin k → E7) :
    (f.compContinuousLinearMap (slotC i B)) x = f (Function.update x i (B (x i))) := by
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, slotC]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem slot_norm {k : ℕ} (i : Fin k) (B : E7 →L[ℝ] E7) (f : MM k) :
    ‖f.compContinuousLinearMap (slotC i B)‖ ≤ 1 * ‖B‖ * ‖f‖ := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ j, ‖slotC i B j‖ ≤ ‖B‖ := by
    calc ∏ j, ‖slotC i B j‖ ≤ ∏ j : Fin k, (if j = i then ‖B‖ else 1) := by
          gcongr with j _
          by_cases h : j = i
          · subst h; simp [slotC]
          · simp only [slotC, Function.update_of_ne h, if_neg h]; exact ContinuousLinearMap.norm_id_le
      _ = ‖B‖ := by simp
  nlinarith [norm_nonneg f, norm_nonneg B]

noncomputable def slotL {k : ℕ} (i : Fin k) : (E7 →L[ℝ] E7) →L[ℝ] MM k →L[ℝ] MM k :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun B f => f.compContinuousLinearMap (slotC i B))
      (by intro B B' f; ext x; simp only [slot_apply, add_apply]
          exact f.map_update_add x i _ _)
      (by intro c B f; ext x; simp only [slot_apply, smul_apply]
          exact f.map_update_smul x i _ _)
      (by intro B f f'; ext x; simp)
      (by intro c B f; ext x; simp))
    1 (fun B f => slot_norm i B f)

theorem slotL_apply {k : ℕ} (i : Fin k) (B : E7 →L[ℝ] E7) (f : MM k) :
    slotL i B f = f.compContinuousLinearMap (slotC i B) := rfl

theorem slotL_bound {k : ℕ} (i : Fin k) (B : E7 →L[ℝ] E7) (f : MM k) :
    ‖slotL i B f‖ ≤ ‖B‖ * ‖f‖ := by
  rw [slotL_apply]; simpa using slot_norm i B f

theorem slotL_bilin {k : ℕ} (i : Fin k) :
    IsBoundedBilinearMap ℝ (fun p : (E7 →L[ℝ] E7) × MM k => slotL i p.1 p.2) where
  add_left := fun x₁ x₂ y => by simp
  smul_left := fun c x y => by simp
  add_right := fun x y₁ y₂ => by simp
  smul_right := fun c x y => by simp
  bound := ⟨1, one_pos, fun x y => by simpa using slotL_bound i x y⟩

/-- Leibniz bound for a bilinear map, pointwise-bound form (no norm on the nested operator space). -/
theorem leibG {X Y Z D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (S : X →L[ℝ] Y →L[ℝ] Z) (hS : ∀ x y, ‖S x y‖ ≤ ‖x‖ * ‖y‖) {f : D → X} {g : D → Y}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (u : D) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun y => S (f y) (g y)) u‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f u‖ * ‖iteratedFDeriv ℝ (n - i) g u‖ := by
  have hS1 : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one (fun f v => by simpa using hS f v)
  have h1 := S.norm_iteratedFDeriv_le_of_bilinear hf hg u (n := n) (by exact_mod_cast hn)
  refine h1.trans ?_
  have hnn : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f u‖ *
        ‖iteratedFDeriv ℝ (n - i) g u‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

/-- Partial pull-back: the first `m` slots are composed with `B u`. -/
noncomputable def gm {k : ℕ} (om : E7 → Alt k) (B : E7 → E7 →L[ℝ] E7) (m : ℕ) (u : E7) : MM k :=
  ((om u).toContinuousMultilinearMap).compContinuousLinearMap
    (fun i : Fin k => if i.val < m then B u else ContinuousLinearMap.id ℝ E7)

theorem gm_zero {k : ℕ} (om : E7 → Alt k) (B : E7 → E7 →L[ℝ] E7) (u : E7) :
    gm om B 0 u = (om u).toContinuousMultilinearMap := by
  ext x; simp [gm]

theorem gm_succ {k : ℕ} (om : E7 → Alt k) (B : E7 → E7 →L[ℝ] E7) {m : ℕ} (hm : m < k) (u : E7) :
    gm om B (m + 1) u = slotL ⟨m, hm⟩ (B u) (gm om B m u) := by
  rw [slotL_apply]
  ext x
  rw [slot_apply]
  simp only [gm, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  by_cases hj : j = (⟨m, hm⟩ : Fin k)
  · subst hj; simp
  · have hjm : j.val ≠ m := fun h => hj (Fin.ext h)
    simp only [Function.update_of_ne hj]
    by_cases h2 : j.val < m
    · simp [h2, show j.val < m + 1 by omega]
    · simp [h2, show ¬ j.val < m + 1 by omega]

theorem gm_k {k : ℕ} (om : E7 → Alt k) (B : E7 → E7 →L[ℝ] E7) (u : E7) :
    gm om B k u = (pullAlt (B u) (om u)).toContinuousMultilinearMap := by
  ext x; simp [gm, pullAlt]

/-- The arithmetic of one induction step. -/
theorem step_arith {n0 n1 n2 b0 b1 b2 a b c C X m : ℝ}
    (l0 : n0 ≤ b0 * a) (l1 : n1 ≤ b0 * b + b1 * a) (l2 : n2 ≤ b0 * c + 2 * b1 * b + b2 * a)
    (hb0 : b0 ≤ C) (hb1 : b1 ≤ C) (hb2 : b2 ≤ C) (n_b0 : 0 ≤ b0) (n_b1 : 0 ≤ b1) (n_b2 : 0 ≤ b2)
    (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) (hC0 : 0 ≤ C) (hX0 : 0 ≤ X) (hm0 : 0 ≤ m)
    (ha : a ≤ X) (hb : b ≤ (m + 1) * X * (1 + C)) (hc : c ≤ ((m + 1) ^ 2 + 1) * X * ((1 + C) * (1 + C))) :
    n0 ≤ X * (1 + C) ∧ n1 ≤ (m + 2) * X * ((1 + C) * (1 + C)) ∧
      n2 ≤ ((m + 2) ^ 2 + 1) * X * ((1 + C) * (1 + C) * (1 + C)) := by
  set t : ℝ := 1 + C with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  have hCt : C ≤ t := by rw [ht]; linarith
  have p1 : b0 * a ≤ t * X := by
    calc _ ≤ C * X := mul_le_mul hb0 ha na hC0
      _ ≤ t * X := mul_le_mul_of_nonneg_right hCt hX0
  have p2 : b0 * b ≤ t * ((m + 1) * X * t) := by
    calc _ ≤ C * ((m + 1) * X * t) := mul_le_mul hb0 hb nb hC0
      _ ≤ _ := mul_le_mul_of_nonneg_right hCt (by positivity)
  have p3 : b1 * a ≤ t * X := by
    calc _ ≤ C * X := mul_le_mul hb1 ha na hC0
      _ ≤ t * X := mul_le_mul_of_nonneg_right hCt hX0
  have p4 : b0 * c ≤ t * (((m + 1) ^ 2 + 1) * X * (t * t)) := by
    calc _ ≤ C * (((m + 1) ^ 2 + 1) * X * (t * t)) := mul_le_mul hb0 hc nc hC0
      _ ≤ _ := mul_le_mul_of_nonneg_right hCt (by positivity)
  have p5 : b1 * b ≤ t * ((m + 1) * X * t) := by
    calc _ ≤ C * ((m + 1) * X * t) := mul_le_mul hb1 hb nb hC0
      _ ≤ _ := mul_le_mul_of_nonneg_right hCt (by positivity)
  have p6 : b2 * a ≤ t * X := by
    calc _ ≤ C * X := mul_le_mul hb2 ha na hC0
      _ ≤ t * X := mul_le_mul_of_nonneg_right hCt hX0
  have q1 : X * t ≤ X * (t * t) := by nlinarith
  have q2 : X * (t * t) ≤ X * (t * t * t) := by nlinarith [mul_nonneg hX0 (by positivity : (0:ℝ) ≤ t * t)]
  have q3 : X * t * m ≤ X * (t * t) * m := mul_le_mul_of_nonneg_right q1 hm0
  have q4 : X * (t * t) * m ≤ X * (t * t * t) * m := mul_le_mul_of_nonneg_right q2 hm0
  have q5 : X * (t * t) * (m * m) ≤ X * (t * t * t) * (m * m) := mul_le_mul_of_nonneg_right q2 (by positivity)
  have q6 : X * t * (m * m) ≤ X * (t * t * t) * (m * m) := mul_le_mul_of_nonneg_right (q1.trans q2) (by positivity)
  have q7 : X * t * m ≤ X * (t * t * t) * m := q3.trans q4
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Induction: jets of the partial pull-backs. -/
theorem gm_jets {k : ℕ} {om : E7 → Alt k} {B : E7 → E7 →L[ℝ] E7} (hom : ContDiff ℝ 2 om) (hB : ContDiff ℝ 2 B)
    (u : E7) {E C : ℝ} (hom0 : ‖om u‖ ≤ E) (hom1 : ‖iteratedFDeriv ℝ 1 om u‖ ≤ E * (1 + C))
    (hom2 : ‖iteratedFDeriv ℝ 2 om u‖ ≤ 2 * E * (1 + C) ^ 2)
    (hB0 : ‖B u‖ ≤ C) (hB1 : ‖iteratedFDeriv ℝ 1 B u‖ ≤ C) (hB2 : ‖iteratedFDeriv ℝ 2 B u‖ ≤ C) :
    ∀ m ≤ k, ContDiff ℝ 2 (gm om B m) ∧ ‖gm om B m u‖ ≤ E * (1 + C) ^ m ∧
      ‖iteratedFDeriv ℝ 1 (gm om B m) u‖ ≤ (m + 1) * E * (1 + C) ^ (m + 1) ∧
      ‖iteratedFDeriv ℝ 2 (gm om B m) u‖ ≤ (((m : ℝ) + 1) ^ 2 + 1) * E * (1 + C) ^ (m + 2) := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) hB0
  have hE0 : 0 ≤ E := le_trans (norm_nonneg _) hom0
  set t : ℝ := 1 + C with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  have hCt : C ≤ t := by rw [ht]; linarith
  intro m
  induction m with
  | zero =>
    intro _
    have hfun : gm om B 0 = fun u' => (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7)
        (ι := Fin k) (F := ℝ)) (om u') := by
      funext u'; rw [gm_zero]; rfl
    rw [hfun]
    refine ⟨(ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7) (ι := Fin k)
      (F := ℝ)).toContinuousLinearMap.contDiff.comp hom, ?_, ?_, ?_⟩
    · simpa using hom0
    · have h1 := LinearIsometry.norm_iteratedFDeriv_comp_left
        (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7) (ι := Fin k) (F := ℝ))
        hom.contDiffAt (x := u) (i := 1) (by exact_mod_cast (by norm_num : 1 ≤ 2))
      refine le_of_eq_of_le h1 ?_
      simpa using hom1
    · have h1 := LinearIsometry.norm_iteratedFDeriv_comp_left
        (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7) (ι := Fin k) (F := ℝ))
        hom.contDiffAt (x := u) (i := 2) (by exact_mod_cast le_refl 2)
      refine le_of_eq_of_le h1 (le_trans hom2 (le_of_eq ?_))
      norm_num
  | succ m ih =>
    intro hm
    obtain ⟨hcd, ha, hb, hc⟩ := ih (by omega)
    have hmk : m < k := by omega
    have hfun : gm om B (m + 1) = fun u' => slotL ⟨m, hmk⟩ (B u') (gm om B m u') := by
      funext u'; exact gm_succ om B hmk u'
    have hSc : ContDiff ℝ 2 (fun u' => slotL ⟨m, hmk⟩ (B u') (gm om B m u')) :=
      (slotL_bilin ⟨m, hmk⟩).contDiff.comp (hB.prodMk hcd)
    rw [hfun]
    have hS : ∀ x y, ‖slotL ⟨m, hmk⟩ x y‖ ≤ ‖x‖ * ‖y‖ := fun x y => slotL_bound _ x y
    have l0 := leibG (slotL ⟨m, hmk⟩) hS hB hcd u (n := 0) (by norm_num)
    have l1 := leibG (slotL ⟨m, hmk⟩) hS hB hcd u (n := 1) (by norm_num)
    have l2 := leibG (slotL ⟨m, hmk⟩) hS hB hcd u (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.cast_one,
      norm_iteratedFDeriv_zero, zero_add] at l0 l1 l2
    simp only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, one_mul,
      norm_iteratedFDeriv_zero, one_add_one_eq_two] at l0 l1 l2
    set P : ℝ := t ^ m with hP
    have hP0 : 0 < P := by positivity
    set X : ℝ := E * P with hX
    have hX0 : 0 ≤ X := by positivity
    have e1 : t ^ (m + 1) = P * t := by rw [hP]; ring
    have e2 : t ^ (m + 2) = P * t * t := by rw [hP]; ring
    have e3 : t ^ (m + 1 + 1) = P * t * t := by rw [hP]; ring
    have e4 : t ^ (m + 1 + 2) = P * t * t * t := by rw [hP]; ring
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hb' : ‖iteratedFDeriv ℝ 1 (gm om B m) u‖ ≤ ((m : ℝ) + 1) * X * t := by
      refine le_trans hb (le_of_eq ?_); rw [e1, hX]; ring
    have hc' : ‖iteratedFDeriv ℝ 2 (gm om B m) u‖ ≤ (((m : ℝ) + 1) ^ 2 + 1) * X * (t * t) := by
      refine le_trans hc (le_of_eq ?_); rw [e2, hX]; ring
    have ha' : ‖gm om B m u‖ ≤ X := ha
    obtain ⟨c0, c1, c2⟩ := step_arith l0 l1 l2 hB0 hB1 hB2 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hC0 hX0 hm0 ha' hb' hc'
    refine ⟨hSc, ?_, ?_, ?_⟩
    · rw [e1]
      have : E * (P * t) = X * t := by rw [hX]; ring
      rw [this]; exact c0
    · rw [e3]
      have : ((↑(m + 1) : ℝ) + 1) * E * (P * t * t) = ((m : ℝ) + 2) * X * (t * t) := by
        rw [hX]; push_cast; ring
      rw [this]; exact c1
    · rw [e4]
      have : (((↑(m + 1) : ℝ) + 1) ^ 2 + 1) * E * (P * t * t * t) = (((m : ℝ) + 2) ^ 2 + 1) * X * (t * t * t) := by
        rw [hX]; push_cast; ring
      rw [this]; exact c2

/-- Smoothness of an alternating-form valued map can be read in the multilinear model. -/
theorem alt_contDiff_of_mult {k : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → Alt k} {n : ℕ∞ω}
    (h : ContDiff ℝ n (fun u => (f u).toContinuousMultilinearMap)) : ContDiff ℝ n f := by
  let T : Alt k →ₗ[ℝ] MM k :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7) (ι := Fin k) (F := ℝ)).toLinearMap
  have hT : Function.Injective T := (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7)
    (ι := Fin k) (F := ℝ)).injective
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.2 hT)
  let rc : MM k →L[ℝ] Alt k := LinearMap.toContinuousLinearMap r
  have : f = fun u => rc ((f u).toContinuousMultilinearMap) := by
    funext u
    have := LinearMap.congr_fun hr (f u)
    exact this.symm
  rw [this]
  exact rc.contDiff.comp h

/-- **Jets of the pull-back through a nonlinear map** (CA1b, with constant `(k+1)²+1`). -/
theorem pull_jets {k : ℕ} {G : E7 → Alt k} {pm : E7 → E7} (hG : ContDiff ℝ 2 G) (hπ : ContDiff ℝ 3 pm) (u : E7)
    {E Cπ : ℝ} (hE : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i G (pm u)‖ ≤ E)
    (hC : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i pm u‖ ≤ Cπ) :
    ContDiff ℝ 2 (fun u' => pullAlt (fderiv ℝ pm u') (G (pm u'))) ∧
    ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun u' => pullAlt (fderiv ℝ pm u') (G (pm u'))) u‖ ≤
      ((k : ℝ) + 3) ^ 2 * (1 + Cπ) ^ (k + 2) * E := by
  have hC0 : 0 ≤ Cπ := le_trans (norm_nonneg _) (hC 1 le_rfl (by norm_num))
  have hE0 : 0 ≤ E := le_trans (norm_nonneg _) (hE 0 (by norm_num))
  set t : ℝ := 1 + Cπ with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  have hGp : ContDiff ℝ 2 (fun u' => G (pm u')) := hG.comp (hπ.of_le (by norm_num))
  have hB : ContDiff ℝ 2 (fun u' => fderiv ℝ pm u') := hπ.fderiv_right (by norm_num)
  have hD : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i pm u‖ ≤ t ^ i := by
    intro i h1 h2
    refine (hC i h1 (by omega)).trans ?_
    calc Cπ ≤ t := by rw [ht]; linarith
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ i := pow_le_pow_right₀ ht1 h1
  have c1 := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := G) (f := pm) (n := 1) (N := 2) hG
    (hπ.of_le (by norm_num)) (by norm_num) u (C := E) (D := t) (fun i hi => hE i (by omega))
    (fun i h1 h2 => hD i h1 (by omega))
  have c2 := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := G) (f := pm) (n := 2) (N := 2) hG
    (hπ.of_le (by norm_num)) (by norm_num) u (C := E) (D := t) (fun i hi => hE i hi)
    (fun i h1 h2 => hD i h1 h2)
  have hB0 : ‖fderiv ℝ pm u‖ ≤ Cπ := by
    have := hC 1 le_rfl (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  have hB1 : ‖iteratedFDeriv ℝ 1 (fun u' => fderiv ℝ pm u') u‖ ≤ Cπ := by
    rw [norm_iteratedFDeriv_fderiv]; exact hC 2 (by norm_num) (by norm_num)
  have hB2 : ‖iteratedFDeriv ℝ 2 (fun u' => fderiv ℝ pm u') u‖ ≤ Cπ := by
    rw [norm_iteratedFDeriv_fderiv]; exact hC 3 (by norm_num) (by norm_num)
  have hom0 : ‖G (pm u)‖ ≤ E := by simpa using hE 0 (by norm_num)
  have hom1 : ‖iteratedFDeriv ℝ 1 (fun u' => G (pm u')) u‖ ≤ E * (1 + Cπ) := by
    refine le_trans c1 (le_of_eq ?_); simp [ht]
  have hom2 : ‖iteratedFDeriv ℝ 2 (fun u' => G (pm u')) u‖ ≤ 2 * E * (1 + Cπ) ^ 2 := by
    refine le_trans c2 (le_of_eq ?_); simp [ht]
  obtain ⟨hcd, h0, h1, h2⟩ := gm_jets hGp hB u hom0 hom1 hom2 hB0 hB1 hB2 k le_rfl
  have hfun : gm (fun u' => G (pm u')) (fun u' => fderiv ℝ pm u') k =
      fun u' => (pullAlt (fderiv ℝ pm u') (G (pm u'))).toContinuousMultilinearMap := by
    funext u'; exact gm_k _ _ u'
  rw [hfun] at hcd h0 h1 h2
  have hF : ContDiff ℝ 2 (fun u' => pullAlt (fderiv ℝ pm u') (G (pm u'))) := alt_contDiff_of_mult hcd
  refine ⟨hF, ?_⟩
  have iso : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun u' => (pullAlt (fderiv ℝ pm u') (G (pm u'))).toContinuousMultilinearMap) u‖ =
      ‖iteratedFDeriv ℝ j (fun u' => pullAlt (fderiv ℝ pm u') (G (pm u'))) u‖ := by
    intro j hj
    exact LinearIsometry.norm_iteratedFDeriv_comp_left
      (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7) (ι := Fin k) (F := ℝ))
      hF.contDiffAt (x := u) (i := j) (by exact_mod_cast hj)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have tk : t ^ k ≤ t ^ (k + 2) := pow_le_pow_right₀ ht1 (by omega)
  have tk1 : t ^ (k + 1) ≤ t ^ (k + 2) := pow_le_pow_right₀ ht1 (by omega)
  have tk0 : 0 ≤ t ^ (k + 2) := by positivity
  intro j hj
  rw [← iso j hj]
  interval_cases j
  · rw [norm_iteratedFDeriv_zero] at *
    simp only [norm_iteratedFDeriv_zero] at h0 ⊢
    calc _ ≤ E * t ^ k := by simpa using h0
      _ ≤ E * t ^ (k + 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hE0 tk0]
  · calc _ ≤ ((k : ℝ) + 1) * E * t ^ (k + 1) := by simpa using h1
      _ ≤ ((k : ℝ) + 1) * E * t ^ (k + 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hE0 tk0, mul_nonneg hk0 (mul_nonneg hE0 tk0), mul_nonneg (mul_nonneg hk0 hk0) (mul_nonneg hE0 tk0)]
  · calc _ ≤ (((k : ℝ) + 1) ^ 2 + 1) * E * t ^ (k + 2) := by simpa using h2
      _ ≤ _ := by nlinarith [mul_nonneg hE0 tk0, mul_nonneg hk0 (mul_nonneg hE0 tk0), mul_nonneg (mul_nonneg hk0 hk0) (mul_nonneg hE0 tk0)]

/-- **CA1d.** Smoothness of the pull-back through a nonlinear map. -/
theorem pull_contDiff {k : ℕ} {G : E7 → Alt k} {pm : E7 → E7} (hG : ContDiff ℝ 2 G) (hπ : ContDiff ℝ 3 pm) :
    ContDiff ℝ 2 (fun u => pullAlt (fderiv ℝ pm u) (G (pm u))) := by
  refine (pull_jets (G := G) (pm := pm) hG hπ 0
    (E := ∑ i ∈ Finset.range 3, ‖iteratedFDeriv ℝ i G (pm 0)‖)
    (Cπ := ∑ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i pm 0‖) ?_ ?_).1
  · intro i hi
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i G (pm 0)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  · intro i h1 h2
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i pm 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))

end CrudeW2
end Approx
end EinsteinSmallDiameter
