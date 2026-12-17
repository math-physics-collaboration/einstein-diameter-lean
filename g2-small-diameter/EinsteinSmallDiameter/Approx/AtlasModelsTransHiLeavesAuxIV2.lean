import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCor
import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux3

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

namespace TrhIV

theorem abs_coord_le' (i : Fin 7) (p : E7) : |E7.coord i p| ≤ ‖p‖ := by
  have h1 : ‖p‖ ^ 2 = ∑ j, E7.coord j p * E7.coord j p := E7.norm_sq_eq p
  have h2 : E7.coord i p * E7.coord i p ≤ ∑ j, E7.coord j p * E7.coord j p :=
    Finset.single_le_sum (f := fun j ↦ E7.coord j p * E7.coord j p) (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  have : E7.coord i p ^ 2 ≤ ‖p‖ ^ 2 := by rw [h1, sq]; exact h2
  exact abs_le_of_sq_le_sq' this (norm_nonneg _) |> fun h => abs_le.2 h

theorem famOff_int (f : Fin 4) (m n m' n' : ℤ) :
    (∃ z : ℤ, (famOff f m' n').1 - (famOff f m n).1 = z) ∧ (∃ z : ℤ, (famOff f m' n').2 - (famOff f m n).2 = z) := by
  fin_cases f <;> simp only [famOff] <;> simp <;>
    exact ⟨⟨2 * m' - 2 * m, by push_cast; ring⟩, ⟨2 * n' - 2 * n, by push_cast; ring⟩⟩


theorem coordL_eq (P : Params) (h : P.L2 = P.L3) (i : Fin 7) : coordL P i = Scales.Lb P := by
  have hL : Scales.Lb P = P.L2 := by
    unfold Scales.Lb
    rw [← h]
    exact Real.sqrt_mul_self (by linarith [P.L2_ge, P.LT_pos])
  rw [hL]
  unfold coordL
  split_ifs
  · rfl
  · exact h.symm

theorem gap_zero {Lb s c o o' x x' : ℝ} (hL : 0 < Lb) (hs : 0 < s) (z : ℤ) (hz : o' - o = z)
    (hx : x = (Lb * o - c) / s) (hx' : x' = (Lb * o' - c) / s) (h : |x' - x| < Lb / s) : z = 0 := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have e : x' - x = Lb * z / s := by rw [hx, hx', ← hz]; field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hL, abs_of_pos hs] at h
  have h2 : Lb / s ≤ Lb * |(z : ℝ)| / s := by
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith
  linarith

theorem plane_fix (P : Params) (y : H) (s W : ℝ) (hs : MdlScale P s) (hreg : 4 * W + 1 < Scales.Lb P / s)
    (g : AllowedMap) (hg : g ∈ inducedMaps P y s) (hdisp : ∀ z, ‖z‖ ≤ W → ‖g.toFun z - z‖ < 4 * W + 1)
    (f : Fin 4) (m n : ℤ) (hQ : bplane P y s f m n ∈ mdlLcl P y s W) :
    ∃ m' n' : ℤ, bplane P y s f m' n' = bplane P y s f m n ∧
      ∀ x, x ∈ bplane P y s f m n ↔ g.toFun x ∈ bplane P y s f m' n' := by
  obtain ⟨k, γ, -, -, hA, hb⟩ := hg
  obtain ⟨m', n', H⟩ := (FieldsAux.plane_exists P y s hs.pos.ne' g k γ hA hb f).1 m n
  obtain ⟨z0, hz0Q, hz0W⟩ := hQ.2
  have hz0n : ‖z0‖ ≤ W := by simpa using hz0W
  have hg0 := (H z0).1 hz0Q
  have hdl := hdisp z0 hz0n
  have hLb : 0 < Scales.Lb P := by
    have : 0 < Scales.Lb P / s := by linarith [norm_nonneg (g.toFun z0 - z0), hdisp z0 hz0n, show 0 ≤ ‖z0‖ from norm_nonneg _]
    exact (div_pos_iff_of_pos_right hs.pos).1 this
  obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := famOff_int f m n m' n'
  have key : ∀ (i : Fin 7) (o o' : ℝ) (z : ℤ), o' - o = z →
      E7.coord i z0 = (coordL P i * o - coordL P i * hY y i) / s →
      E7.coord i (g.toFun z0) = (coordL P i * o' - coordL P i * hY y i) / s → z = 0 := by
    intro i o o' z hz h1 h2
    refine gap_zero (c := Scales.Lb P * hY y i) hLb hs.pos z hz (x := E7.coord i z0) (x' := E7.coord i (g.toFun z0))
      ?_ ?_ ?_
    · rw [h1, coordL_eq P hs.L23]
    · rw [h2, coordL_eq P hs.L23]
    · refine lt_of_le_of_lt ?_ (hdl.trans hreg)
      rw [← map_sub]
      exact abs_coord_le' i _
  have e1 : z1 = 0 := by
    have hq := hz0Q
    have hq' := hg0
    simp only [bplane, FieldsAux.mem_cylPlane] at hq hq'
    exact key _ _ _ z1 hz1 hq.1 hq'.1
  have e2 : z2 = 0 := by
    have hq := hz0Q
    have hq' := hg0
    simp only [bplane, FieldsAux.mem_cylPlane] at hq hq'
    exact key _ _ _ z2 hz2 hq.2 hq'.2
  have hoff : famOff f m' n' = famOff f m n := by
    refine Prod.ext ?_ ?_
    · have : (famOff f m' n').1 - (famOff f m n).1 = 0 := by rw [hz1, e1]; simp
      linarith
    · have : (famOff f m' n').2 - (famOff f m n).2 = 0 := by rw [hz2, e2]; simp
      linarith
  refine ⟨m', n', ?_, H⟩
  simp only [bplane]
  rw [hoff]

theorem hcl_main (P : Params) (y : H) (s W : ℝ) (hs : MdlScale P s) (hreg : 4 * W + 1 < Scales.Lb P / s)
    (g : AllowedMap) (hg : g ∈ inducedMaps P y s) (hdisp : ∀ z, ‖z‖ ≤ W → ‖g.toFun z - z‖ < 4 * W + 1) :
    g ∈ clusterMaps P y s W := by
  refine ⟨hg, ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨Q, hQ, hp⟩, rfl⟩
    obtain ⟨⟨f, m, n⟩, rfl⟩ := hQ.1
    obtain ⟨m', n', heq, H⟩ := plane_fix P y s W hs hreg g hg hdisp f m n hQ
    refine ⟨_, hQ, ?_⟩
    have := (H p).1 hp
    show g.toFun p ∈ bplane P y s f m n
    rw [← heq]; exact this
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨⟨f, m, n⟩, rfl⟩ := hQ.1
    obtain ⟨m', n', heq, H⟩ := plane_fix P y s W hs hreg g hg hdisp f m n hQ
    have hgx : g.toFun (g.A.symm (x - g.b)) = x := by simp [AllowedMap.toFun]
    refine ⟨g.A.symm (x - g.b), ⟨_, hQ, ?_⟩, hgx⟩
    refine (H _).2 ?_
    rw [hgx, heq]; exact hx

theorem hcl_IV' (P : Params) (y₀ : H) (s : ℝ) (hs : MdlScale P s) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hreg : s / Scales.Lb P < hiC1 t) (R : ℝ) :
    ∀ g ∈ inducedMaps P y₀ s, ∀ p : E7, ‖p‖ ≤ min R (modelS t) + 1 → ‖g.toFun p‖ ≤ min R (modelS t) + 1 →
      g ∈ clusterMaps P y₀ s (hiW t) := by
  intro g hg p hp hgp
  have hS : 2 ≤ modelS t := by
    have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
    unfold modelS
    linarith
  have hRS : min R (modelS t) ≤ modelS t := min_le_right _ _
  have hW : hiW t = 2 * modelS t + 4 := rfl
  have hLb : 0 < Scales.Lb P := lt_of_lt_of_le hs.pos hs.le
  have hreg' : 4 * hiW t + 1 < Scales.Lb P / s := by
    unfold hiC1 at hreg
    rw [div_lt_div_iff₀ hLb (by rw [hW]; linarith)] at hreg
    rw [lt_div_iff₀ hs.pos]
    linarith
  refine hcl_main P y₀ s (hiW t) hs hreg' g hg (fun z hz => ?_)
  have h1 : g.toFun z - g.toFun p = g.A (z - p) := by
    simp [AllowedMap.toFun, map_sub]
  have h2 : ‖g.toFun z - g.toFun p‖ = ‖z - p‖ := by rw [h1]; exact g.A.norm_map _
  have h3 : ‖z - p‖ ≤ ‖z‖ + ‖p‖ := norm_sub_le _ _
  have h4 : ‖g.toFun z - z‖ ≤ ‖g.toFun z - g.toFun p‖ + ‖g.toFun p‖ + ‖z‖ := by
    calc ‖g.toFun z - z‖ = ‖(g.toFun z - g.toFun p) + g.toFun p - z‖ := by congr 1; abel
      _ ≤ ‖(g.toFun z - g.toFun p) + g.toFun p‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  rw [h2] at h4
  rw [hW] at hz ⊢
  linarith

end TrhIV
end Approx
end EinsteinSmallDiameter
