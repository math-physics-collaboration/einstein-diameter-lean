import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFieldsAux2

/-! Algebra of the lemma NF4 (`arrAllowed_L`): a deck element acting on exponential coordinates by a sign matrix plus a
shift has a shift with vanishing base part and fibre part in `2 L_T ℤ`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace NearAux

theorem gA_sign (k : Ix) : ∃ e1 e2 e3 e4 e5 e6 : ℝ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧
    (e4 = 1 ∨ e4 = -1) ∧ (e5 = 1 ∨ e5 = -1) ∧ (e6 = 1 ∨ e6 = -1) ∧ e1 = e2 * e3 ∧ e1 = e4 * e5 ∧
    ∀ y : H, gA k y = ⟨e1 * y.y1, e2 * y.y2, e3 * y.y3, e4 * y.y4, e5 * y.y5, e6 * y.y6⟩ := by
  cases k
  · exact ⟨1, 1, 1, 1, 1, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩
  · exact ⟨-1, -1, 1, -1, 1, -1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩
  · exact ⟨-1, 1, -1, 1, -1, -1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩
  · exact ⟨1, -1, -1, -1, -1, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩
  · exact ⟨1, 1, 1, -1, -1, -1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩
  · exact ⟨-1, -1, 1, 1, -1, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩
  · exact ⟨-1, 1, -1, -1, 1, 1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩
  · exact ⟨1, -1, -1, 1, 1, -1, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun y => by ext <;> simp [gA]⟩

theorem sv_form (k : Ix) : ∃ a b : ℤ, (sv k).y1 = 0 ∧ (sv k).y2 = 2 * a ∧ (sv k).y3 = 2 * b ∧ (sv k).y4 = 0 ∧
    (sv k).y5 = 0 ∧ (sv k).y6 = 0 := by
  cases k
  · exact ⟨0, 0, by simp [sv]⟩
  · exact ⟨0, 1, by simp [sv, sv1]⟩
  · exact ⟨1, 0, by simp [sv, sv2]⟩
  · exact ⟨-1, 1, by simp [sv, sv3]⟩
  · exact ⟨0, 0, by simp [sv]⟩
  · exact ⟨0, 1, by simp [sv, sv1]⟩
  · exact ⟨1, 0, by simp [sv, sv2]⟩
  · exact ⟨-1, 1, by simp [sv, sv3]⟩

theorem hExpAt_y1 (P : Params) (o : H) (w : E6) : (hExpAt P o w).y1 =
    o.y1 + w 0 / P.LT + (w 2 / P.L3) * (o.y2 + w 1 / (2 * P.L2)) + (w 4 / P.L3) * (o.y4 + w 3 / (2 * P.L2)) := by
  have h : (hExpAt P o w).y1 = o.y1 + 1 * w 0 / P.LT + (w 2 / P.L3) * (o.y2 * 1 + 1 ^ 2 * w 1 / (2 * P.L2)) +
      (w 4 / P.L3) * (o.y4 * 1 + 1 ^ 2 * w 3 / (2 * P.L2)) := rfl
  rw [h]; ring
theorem hExpAt_y2 (P : Params) (o : H) (w : E6) : (hExpAt P o w).y2 = o.y2 + w 1 / P.L2 := by
  have h : (hExpAt P o w).y2 = o.y2 + 1 * w 1 / P.L2 := rfl
  rw [h]; ring
theorem hExpAt_y3 (P : Params) (o : H) (w : E6) : (hExpAt P o w).y3 = o.y3 + w 2 / P.L3 := by
  have h : (hExpAt P o w).y3 = o.y3 + 1 * w 2 / P.L3 := rfl
  rw [h]; ring
theorem hExpAt_y4 (P : Params) (o : H) (w : E6) : (hExpAt P o w).y4 = o.y4 + w 3 / P.L2 := by
  have h : (hExpAt P o w).y4 = o.y4 + 1 * w 3 / P.L2 := rfl
  rw [h]; ring
theorem hExpAt_y5 (P : Params) (o : H) (w : E6) : (hExpAt P o w).y5 = o.y5 + w 4 / P.L3 := by
  have h : (hExpAt P o w).y5 = o.y5 + 1 * w 4 / P.L3 := rfl
  rw [h]; ring
theorem hExpAt_y6 (P : Params) (o : H) (w : E6) : (hExpAt P o w).y6 =
    o.y6 + w 5 / P.LT + (w 3 / P.L2) * (o.y3 + w 2 / (2 * P.L3)) + (w 4 / P.L3) * (o.y2 + w 1 / (2 * P.L2)) := by
  have h : (hExpAt P o w).y6 = o.y6 + 1 * w 5 / P.LT + (w 3 / P.L2) * (o.y3 * 1 + 1 ^ 2 * w 2 / (2 * P.L3)) +
      (w 4 / P.L3) * (o.y2 * 1 + 1 ^ 2 * w 1 / (2 * P.L2)) := rfl
  rw [h]; ring

theorem coord_eqs (P : Params) (o : H) (k : Ix) (γ : H) (δ c : Fin 6 → ℝ)
    (e1 e2 e3 e4 e5 e6 : ℝ)
    (hg : ∀ y : H, gA k y = ⟨e1 * y.y1, e2 * y.y2, e3 * y.y3, e4 * y.y4, e5 * y.y5, e6 * y.y6⟩)
    (a b : ℤ) (s1 : (sv k).y1 = 0) (s2 : (sv k).y2 = 2 * a) (s3 : (sv k).y3 = 2 * b) (s4 : (sv k).y4 = 0)
    (s5 : (sv k).y5 = 0) (s6 : (sv k).y6 = 0)
    (h : ∀ w : E6, (L γ * L (sv k) * ofAut (gA k)) (hExpAt P o w) =
      hExpAt P o (WithLp.toLp 2 fun a => δ a * w a + c a)) (a0 a1 a2 a3 a4 a5 : ℝ) :
    let H1 := o.y1 + a0 / P.LT + (a2 / P.L3) * (o.y2 + a1 / (2 * P.L2)) + (a4 / P.L3) * (o.y4 + a3 / (2 * P.L2))
    let H2 := o.y2 + a1 / P.L2
    let H3 := o.y3 + a2 / P.L3
    let H4 := o.y4 + a3 / P.L2
    let H5 := o.y5 + a4 / P.L3
    let H6 := o.y6 + a5 / P.LT + (a3 / P.L2) * (o.y3 + a2 / (2 * P.L3)) + (a4 / P.L3) * (o.y2 + a1 / (2 * P.L2))
    let b0 := δ 0 * a0 + c 0
    let b1 := δ 1 * a1 + c 1
    let b2 := δ 2 * a2 + c 2
    let b3 := δ 3 * a3 + c 3
    let b4 := δ 4 * a4 + c 4
    let b5 := δ 5 * a5 + c 5
    γ.y1 + (e1 * H1 + (2 * a) * (e3 * H3)) + γ.y2 * (2 * b + e3 * H3) + γ.y4 * (e5 * H5)
        = o.y1 + b0 / P.LT + (b2 / P.L3) * (o.y2 + b1 / (2 * P.L2)) + (b4 / P.L3) * (o.y4 + b3 / (2 * P.L2)) ∧
    γ.y2 + (2 * a + e2 * H2) = o.y2 + b1 / P.L2 ∧
    γ.y3 + (2 * b + e3 * H3) = o.y3 + b2 / P.L3 ∧
    γ.y4 + (e4 * H4) = o.y4 + b3 / P.L2 ∧
    γ.y5 + (e5 * H5) = o.y5 + b4 / P.L3 ∧
    γ.y6 + (e6 * H6 + (2 * a) * (e5 * H5) + (2 * b) * (e4 * H4)) + γ.y2 * (e5 * H5) + γ.y3 * (e4 * H4) =
      o.y6 + b5 / P.LT + (b3 / P.L2) * (o.y3 + b2 / (2 * P.L3)) + (b4 / P.L3) * (o.y2 + b1 / (2 * P.L2)) := by
  intro H1 H2 H3 H4 H5 H6 b0 b1 b2 b3 b4 b5
  have hw := h (WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5])
  simp only [Equiv.Perm.mul_apply, L_apply, ofAut_apply, hg] at hw
  have c1 := congrArg H.y1 hw
  have c2 := congrArg H.y2 hw
  have c3 := congrArg H.y3 hw
  have c4 := congrArg H.y4 hw
  have c5 := congrArg H.y5 hw
  have c6 := congrArg H.y6 hw
  simp only [H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, hExpAt_y1, hExpAt_y2, hExpAt_y3,
    hExpAt_y4, hExpAt_y5, hExpAt_y6, s1, s2, s3, s4, s5, s6] at c1 c2 c3 c4 c5 c6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [H1, H3, H5, b0, b1, b2, b3, b4] using c1
  · simpa [H2, b1] using c2
  · simpa [H3, b2] using c3
  · simpa [H4, b3] using c4
  · simpa [H5, b4] using c5
  · simpa [H3, H4, H5, H6, b2, b3, b4, b5, b1] using c6

theorem int_of_pm {e : ℝ} (h : e = 1 ∨ e = -1) (m : ℤ) : ∃ z : ℤ, (z : ℝ) = e * m := by
  rcases h with rfl | rfl
  · exact ⟨m, by simp⟩
  · exact ⟨-m, by simp⟩

theorem int_of_pm2 {e : ℝ} (h : e = 1 ∨ e = -1) (m : ℤ) : ∃ z : ℤ, 2 * (z : ℝ) = (e - 1) * m := by
  rcases h with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨-m, by push_cast; ring⟩

theorem key_shift (P : Params) (o : H) (k : Ix) (γ : H) (hγ : γ ∈ Gamma) (δ c : Fin 6 → ℝ)
    (ho4 : ∃ n : ℤ, o.y4 = n) (ho5 : ∃ n : ℤ, o.y5 = n) (ho6 : ∃ n : ℤ, o.y6 = n)
    (h : ∀ w : E6, (L γ * L (sv k) * ofAut (gA k)) (hExpAt P o w) =
      hExpAt P o (WithLp.toLp 2 fun a => δ a * w a + c a)) :
    c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ ∃ N : ℤ, c 5 = 2 * N * P.LT := by
  obtain ⟨e1, e2, e3, e4, e5, e6, h1, h2, h3, h4, h5, h6, r23, r45, hg⟩ := gA_sign k
  obtain ⟨a, b, s1, s2, s3, s4, s5, s6⟩ := sv_form k
  obtain ⟨⟨_, ⟨g2, hg2⟩, ⟨g3, hg3⟩, _, _, ⟨g6, hg6⟩⟩, _⟩ := (mem_Gamma_iff γ).1 hγ
  obtain ⟨n4, hn4⟩ := ho4
  obtain ⟨n5, hn5⟩ := ho5
  obtain ⟨n6, hn6⟩ := ho6
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hLT := P.LT_pos
  have hL2' : P.L2⁻¹ ≠ 0 := inv_ne_zero hL2.ne'
  have hL3' : P.L3⁻¹ ≠ 0 := inv_ne_zero hL3.ne'
  have hLT' : P.LT⁻¹ ≠ 0 := inv_ne_zero hLT.ne'
  have E := coord_eqs P o k γ δ c e1 e2 e3 e4 e5 e6 hg a b s1 s2 s3 s4 s5 s6 h
  have E0 := E 0 0 0 0 0 0
  have Ea1 := E 0 1 0 0 0 0
  have Ea2 := E 0 0 1 0 0 0
  have Ea3 := E 0 0 0 1 0 0
  have Ea4 := E 0 0 0 0 1 0
  dsimp only at E0 Ea1 Ea2 Ea3 Ea4
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := E0
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := Ea1
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := Ea2
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Ea3
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := Ea4
  have he2 : e2 * e2 = 1 := by rcases h2 with rfl | rfl <;> norm_num
  have he3 : e3 * e3 = 1 := by rcases h3 with rfl | rfl <;> norm_num
  have he4 : e4 * e4 = 1 := by rcases h4 with rfl | rfl <;> norm_num
  have he5 : e5 * e5 = 1 := by rcases h5 with rfl | rfl <;> norm_num
  have ne2 : e2 ≠ 0 := fun h0 => by rw [h0] at he2; norm_num at he2
  have ne3 : e3 ≠ 0 := fun h0 => by rw [h0] at he3; norm_num at he3
  have ne4 : e4 ≠ 0 := fun h0 => by rw [h0] at he4; norm_num at he4
  have ne5 : e5 ≠ 0 := fun h0 => by rw [h0] at he5; norm_num at he5
  -- the sign relations `δ = e`
  have d1 : δ 1 = e2 := by
    have : (e2 - δ 1) * P.L2⁻¹ = 0 := by linear_combination u2 - p2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL2'
  have d2 : δ 2 = e3 := by
    have : (e3 - δ 2) * P.L3⁻¹ = 0 := by linear_combination v3 - p3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL3'
  have d3 : δ 3 = e4 := by
    have : (e4 - δ 3) * P.L2⁻¹ = 0 := by linear_combination w4 - p4
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL2'
  have d4 : δ 4 = e5 := by
    have : (e5 - δ 4) * P.L3⁻¹ = 0 := by linear_combination x5 - p5
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL3'
  -- vanishing of the base shifts
  have c1z : c 1 = 0 := by
    have m0 : (e1 * o.y2 + (2 * a + γ.y2) * e3 - δ 2 * (o.y2 + c 1 * P.L2⁻¹ / 2)) * P.L3⁻¹ = 0 := by
      linear_combination v1 - p1
    have m1 : e1 * o.y2 + (2 * a + γ.y2) * e3 - δ 2 * (o.y2 + c 1 * P.L2⁻¹ / 2) = 0 := by
      rcases mul_eq_zero.1 m0 with h | h
      · exact h
      · exact absurd h hL3'
    rw [d2, r23] at m1
    have : e3 * (c 1 * P.L2⁻¹) = 0 := by linear_combination 2 * m1 - 2 * e3 * p2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ne3
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hL2'
  have c2z : c 2 = 0 := by
    have : (c 2 * δ 1) * (P.L3⁻¹ * P.L2⁻¹) = 0 := by linear_combination (-2) * u1 + 2 * p1
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · rw [d1] at h; exact absurd h ne2
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hL3'
      · exact absurd h hL2'
  have c4z : c 4 = 0 := by
    have : (c 4 * δ 3) * (P.L3⁻¹ * P.L2⁻¹) = 0 := by linear_combination (-2) * w1 + 2 * p1
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · rw [d3] at h; exact absurd h ne4
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hL3'
      · exact absurd h hL2'
  have c3z : c 3 = 0 := by
    have m0 : (e1 * o.y4 + γ.y4 * e5 - δ 4 * (o.y4 + c 3 * P.L2⁻¹ / 2)) * P.L3⁻¹ = 0 := by
      linear_combination x1 - p1
    have m1 : e1 * o.y4 + γ.y4 * e5 - δ 4 * (o.y4 + c 3 * P.L2⁻¹ / 2) = 0 := by
      rcases mul_eq_zero.1 m0 with h | h
      · exact h
      · exact absurd h hL3'
    rw [d4, r45] at m1
    have : e5 * (c 3 * P.L2⁻¹) = 0 := by linear_combination 2 * m1 - 2 * e5 * p4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ne5
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hL2'
  refine ⟨c1z, c2z, c3z, c4z, ?_⟩
  obtain ⟨z6, hz6⟩ := int_of_pm2 h6 n6
  obtain ⟨z5, hz5⟩ := int_of_pm h5 ((a + g2) * n5)
  obtain ⟨z4, hz4⟩ := int_of_pm h4 ((b + g3) * n4)
  refine ⟨g6 + z6 + z5 + z4, ?_⟩
  have hk : c 5 * P.LT⁻¹ = 2 * ((g6 + z6 + z5 + z4 : ℤ) : ℝ) := by
    rw [c3z, c4z] at p6
    push_cast
    rw [hg6, hn6, hn5, hn4, hg2, hg3] at p6
    push_cast at p6 hz5 hz4 ⊢
    linear_combination (-1) * p6 - hz6 - 2 * hz5 - 2 * hz4
  have : c 5 = (c 5 * P.LT⁻¹) * P.LT := by field_simp
  rw [this, hk]

end NearAux
end Approx
end EinsteinSmallDiameter
