import EinsteinSmallDiameter.Approx.ExtGammaMatchAux11

/-!
# `ExtGammaMatchAux12`: coordinates of `D ghF`, jets of `oc`, `oc2` and of wedges
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-! ### jets of `oc`, `oc2`, wedges of `oc`'s, composition with `wProj` -/

theorem jb_oc : ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set E7} (hU : IsOpen U) (c : Fin 7 → E7 → ℝ) (C : ℝ), 0 ≤ C →
    (∀ j, JB 3 U (c j) C) → JB 3 U (fun v ↦ oc (fun j ↦ c j v)) (K * C) := by
  refine ⟨∑ j, ‖tfm j‖, Finset.sum_nonneg fun j _ ↦ norm_nonneg _, fun {U} hU c C hC h ↦ ?_⟩
  have := JB.sum (n := 3) hU (Finset.univ : Finset (Fin 7)) (f := fun j v ↦ c j v • tfm j)
    (c := fun j ↦ C * ‖tfm j‖) (fun j _ ↦ (h j).smul_vec hU hC (tfm j))
  refine this.mono le_rfl (le_of_eq ?_)
  rw [← Finset.mul_sum, mul_comm]

theorem jb_oc2 : ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set E7} (hU : IsOpen U) (q : Fin 7 → Fin 7 → E7 → ℝ) (C : ℝ), 0 ≤ C →
    (∀ i j, JB 3 U (q i j) C) → JB 3 U (fun v ↦ oc2 (fun i j ↦ q i j v)) (K * C) := by
  refine ⟨∑ i, ∑ j, ‖ContinuousAlternatingMap.wedge (tfm i) (tfm j)‖,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _, fun {U} hU q C hC h ↦ ?_⟩
  have := JB.sum (n := 3) hU (Finset.univ : Finset (Fin 7))
    (f := fun i v ↦ ∑ j, q i j v • ContinuousAlternatingMap.wedge (tfm i) (tfm j))
    (c := fun i ↦ ∑ j, C * ‖ContinuousAlternatingMap.wedge (tfm i) (tfm j)‖)
    (fun i _ ↦ JB.sum (n := 3) hU (Finset.univ : Finset (Fin 7))
      (f := fun j v ↦ q i j v • ContinuousAlternatingMap.wedge (tfm i) (tfm j))
      (c := fun j ↦ C * ‖ContinuousAlternatingMap.wedge (tfm i) (tfm j)‖)
      (fun j _ ↦ (h i j).smul_vec hU hC _))
  refine this.mono le_rfl (le_of_eq ?_)
  simp only [← Finset.mul_sum, mul_comm]

theorem jb_wedge_oc : ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set E7} (hU : IsOpen U) (c d : Fin 7 → E7 → ℝ) (C₁ C₂ : ℝ),
    0 ≤ C₁ → 0 ≤ C₂ → (∀ j, JB 3 U (c j) C₁) → (∀ j, JB 3 U (d j) C₂) →
      JB 3 U (fun v ↦ ContinuousAlternatingMap.wedge (oc (fun j ↦ c j v)) (oc (fun j ↦ d j v))) (K * C₁ * C₂) := by
  obtain ⟨K, hK0, hK⟩ := jb_oc2
  refine ⟨8 * K, by positivity, fun {U} hU c d C₁ C₂ h1 h2 hc hd ↦ ?_⟩
  have := hK hU (fun i j v ↦ c i v * d j v) (8 * C₁ * C₂) (by positivity)
    (fun i j ↦ jb_mul3 hU h1 h2 (hc i) (hd j))
  refine (this.mono le_rfl (le_of_eq (by ring))).congr hU (fun v _ ↦ ?_)
  exact (wedge_oc_oc _ _).symm

/-- composition with `wProj`: a jet on the unit ball of `E4` gives a jet on the unit ball of `E7`. -/
theorem jb_wProj {f : E4 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : JB 3 (ball (0 : E4) 1) f c) :
    JB 3 (ball (0 : E7) 1) (fun v ↦ f (wProj v)) ((Nat.factorial 3 : ℝ) * c) := by
  have hn : ‖(wProj : E7 →L[ℝ] E4)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p ↦ by simpa using prc_wProj_norm_le p)
  have hmaps : Set.MapsTo (fun p : E7 ↦ wProj p) (ball (0 : E7) 1) (ball (0 : E4) 1) := fun p hp ↦ by
    rw [mem_ball_zero_iff] at hp ⊢
    exact lt_of_le_of_lt (prc_wProj_norm_le p) hp
  have := JB.comp (n := 3) isOpen_ball isOpen_ball (g := f) (f := fun p : E7 ↦ wProj p)
    (d := ‖(wProj : E7 →L[ℝ] E4)‖) (C := c) hf.1 (jb_clm_ball_gen (wProj : E7 →L[ℝ] E4)) hmaps hc
    (fun x hx i hi ↦ hf.2 i hi _ (hmaps hx))
  refine this.mono le_rfl (le_of_eq ?_)
  have : max ‖(wProj : E7 →L[ℝ] E4)‖ 1 = 1 := max_eq_right hn
  rw [this]; simp

/-! ### coordinates of `D ghF` -/

/-- the coordinate indices of `wProj` in `ℝ⁷`. -/
def idx4 : Fin 4 → Fin 7 := ![0, 4, 5, 6]

/-- the coefficient array `(h₀, 0, 0, 0, h₁, h₂, h₃)`. -/
def cz (h : Fin 4 → ℝ) : Fin 7 → ℝ := ![h 0, 0, 0, 0, h 1, h 2, h 3]

theorem E4_decomp (u : E4) : u = ∑ a : Fin 4, u.ofLp a • e4 a := by
  have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
  have h2 : ∀ x, ((EuclideanSpace.basisFun (Fin 4) ℝ).repr u).ofLp x = u.ofLp x := fun x ↦ rfl
  simp only [EuclideanSpace.basisFun_apply, h2] at this
  exact this.symm

/-- a covector of `ℝ⁷` as a one-form. -/
noncomputable def al7 (φ : E7 →L[ℝ] ℝ) : Alt 1 := ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) φ

theorem tfm_eq (m : Fin 7) : tfm m = al7 (E7.coord m) := rfl

theorem coord_idx4 (u : E7) (a : Fin 4) : E7.coord (idx4 a) u = (wProj u).ofLp a := by
  fin_cases a <;> rfl

theorem al7_comp_G (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (φ : C2 →L[ℝ] ℝ) (v : E7) :
    al7 (φ.comp (Gm P north x₀ ψ₀ s v)) =
      oc (cz (fun a ↦ φ (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 a)))) := by
  have key : ∀ u : E7, φ (Gm P north x₀ ψ₀ s v u) =
      ∑ a : Fin 4, φ (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v) (e4 a)) * E7.coord (idx4 a) u := by
    intro u
    unfold Gm
    simp only [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [E4_decomp (wProj u)]
    simp only [map_sum, map_smul, smul_eq_mul, coord_idx4]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  ext m
  simp only [al7, ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply, oc,
    cz, tfm]
  rw [key]
  simp [Fin.sum_univ_succ, Fin.sum_univ_four, tfm, idx4]

end EGM9
end Approx
end EinsteinSmallDiameter
