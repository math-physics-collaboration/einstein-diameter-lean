import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux1

/-! Helper lemmas for the lemma F3 `mdlLall_locFin` of `AtlasModelsDefsFields.lean`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace FieldsAux

theorem abs_coord_le (c : Fin 7) (p : E7) : |E7.coord c p| ≤ ‖p‖ := by
  have h1 : E7.coord c p * E7.coord c p ≤ ‖p‖ ^ 2 := by
    rw [E7.norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => E7.coord i p * E7.coord i p)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ c)
  exact abs_le_of_sq_le_sq (by nlinarith) (norm_nonneg _)

theorem famOff_sub (f : Fin 4) (m n m' n' : ℤ) :
    (famOff f m n).1 - (famOff f m' n').1 = 2 * ((m : ℝ) - m') ∧
      (famOff f m n).2 - (famOff f m' n').2 = 2 * ((n : ℝ) - n') := by
  fin_cases f <;> simp [famOff] <;> constructor <;> ring

theorem int_zero_of_abs_lt (d : ℤ) (u : ℝ) (hu : 1 ≤ u) (h : |u * (2 * (d : ℝ))| < 2) : d = 0 := by
  by_contra hd
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have : |u * (2 * (d : ℝ))| = u * 2 * |(d : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u)]; norm_num; ring
  rw [this] at h
  nlinarith

theorem coordL_eq (P : Params) (hL : P.L2 = P.L3) (c : Fin 7) : coordL P c = P.L2 := by
  unfold coordL; split_ifs <;> simp [hL]

theorem unique_idx (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) (f : Fin 4) (m n m' n' : ℤ) (x p p' : E7)
    (hp : p ∈ bplane P y s f m n) (hp' : p' ∈ bplane P y s f m' n') (hx : p ∈ ball x 1) (hx' : p' ∈ ball x 1) :
    m = m' ∧ n = n' := by
  have hL2 : 0 < P.L2 := P.L2_pos
  have hLb : Scales.Lb P = P.L2 := by
    unfold Scales.Lb; rw [← hs.L23]; exact Real.sqrt_mul_self hL2.le
  have hu : 1 ≤ P.L2 / s := by
    rw [le_div_iff₀ hs.pos]; have := hs.le; rw [hLb] at this; linarith
  simp only [bplane, mem_cylPlane, coordL_eq P hs.L23] at hp hp'
  rw [Metric.mem_ball, dist_eq_norm] at hx hx'
  obtain ⟨d1, d2⟩ := famOff_sub f m n m' n'
  have hb1 := abs_coord_le (famIJ f).1 (p - x)
  have hb2 := abs_coord_le (famIJ f).2 (p - x)
  have hb1' := abs_coord_le (famIJ f).1 (p' - x)
  have hb2' := abs_coord_le (famIJ f).2 (p' - x)
  simp only [map_sub] at hb1 hb2 hb1' hb2'
  have hlt : ∀ c : Fin 7, |E7.coord c p - E7.coord c p'| < 2 := by
    intro c
    have a1 := abs_coord_le c (p - x)
    have a2 := abs_coord_le c (p' - x)
    simp only [map_sub] at a1 a2
    have : E7.coord c p - E7.coord c p' = (E7.coord c p - E7.coord c x) - (E7.coord c p' - E7.coord c x) := by ring
    rw [this]
    calc _ ≤ |E7.coord c p - E7.coord c x| + |E7.coord c p' - E7.coord c x| := abs_sub _ _
      _ < 2 := by linarith
  have e1 : E7.coord (famIJ f).1 p - E7.coord (famIJ f).1 p' = P.L2 / s * (2 * ((m : ℝ) - m')) := by
    rw [hp.1, hp'.1, ← d1]; field_simp; ring
  have e2 : E7.coord (famIJ f).2 p - E7.coord (famIJ f).2 p' = P.L2 / s * (2 * ((n : ℝ) - n')) := by
    rw [hp.2, hp'.2, ← d2]; field_simp; ring
  have g1 := hlt (famIJ f).1
  have g2 := hlt (famIJ f).2
  rw [e1] at g1
  rw [e2] at g2
  have k1 := int_zero_of_abs_lt (m - m') _ hu (by push_cast; exact g1)
  have k2 := int_zero_of_abs_lt (n - n') _ hu (by push_cast; exact g2)
  exact ⟨by omega, by omega⟩

theorem mdlLall_locFin' (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) (x : E7) :
    {Q ∈ mdlLall P y s | ((Q : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {Q ∈ mdlLall P y s | ((Q : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ 16 := by
  classical
  let g : Fin 4 → AffineSubspace ℝ E7 := fun f =>
    if h : ∃ m n : ℤ, ((bplane P y s f m n : Set E7) ∩ ball x 1).Nonempty then
      bplane P y s f h.choose h.choose_spec.choose
    else bplane P y s f 0 0
  have hsub : {Q ∈ mdlLall P y s | ((Q : Set E7) ∩ ball x 1).Nonempty} ⊆ Set.range g := by
    rintro Q ⟨⟨q, rfl⟩, p, hpQ, hpb⟩
    refine ⟨q.1, ?_⟩
    have h : ∃ m n : ℤ, ((bplane P y s q.1 m n : Set E7) ∩ ball x 1).Nonempty := ⟨q.2.1, q.2.2, p, hpQ, hpb⟩
    simp only [g, dif_pos h]
    obtain ⟨p', hp'Q, hp'b⟩ := h.choose_spec.choose_spec
    obtain ⟨e1, e2⟩ := unique_idx P y s hs q.1 _ _ _ _ x p' p hp'Q hpQ hp'b hpb
    exact congrArg₂ (fun a b => bplane P y s q.1 a b) e1 e2
  have hfin := Set.finite_range g
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ]; simp

end FieldsAux
end Approx
end EinsteinSmallDiameter
