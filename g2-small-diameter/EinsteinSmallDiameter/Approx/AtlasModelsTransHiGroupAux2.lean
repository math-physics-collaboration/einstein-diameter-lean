import EinsteinSmallDiameter.Approx.AtlasModelsTransHiGroupAux1

/-! D1–D3 (`AtlasModelsTransHiGroup`): proofs. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace TrhGroupAux

theorem deck_decomp (h : Pihat) : ∃ (u v m n p r : ℤ) (k : Ix), (u - v) % 2 = 0 ∧ (m - n) % 2 = 0 ∧
    (p - r) % 2 = 0 ∧ h.1 = L (gam u v m n p r) * Q k := by
  obtain ⟨c, ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩, k, hk⟩ := Pihat_subset_Aset h.2
  exact ⟨u, v, m, n, p, r, k, h1, h2, h3, hk⟩

theorem sign_exists_aux (P : Params) (h : Pihat) :
    ∃ (k : Fin 8) (γ : Fin 4 → ℤ), Even (γ 0 - γ 2) ∧ Even (γ 1 - γ 3) ∧ TrhSign P h (sgnV k) ∧
      ∀ (y : H) (i : Fin 4), hY ((h.1 : Equiv.Perm H) y) (bIdx i) =
        sgnR k (bIdx i) * hY y (bIdx i) + (2 * γ i + sK k i) := by
  obtain ⟨u, v, m, n, p, r, k, h1, h2, h3, he⟩ := deck_decomp h
  refine ⟨ixF k, ![m, p, n, r], ?_, ?_, trhSign_of_eq P h (gam_mem h1 h2 h3) k he, ?_⟩
  · show Even (m - n)
    exact Int.even_iff.mpr (by omega)
  · show Even (p - r)
    exact Int.even_iff.mpr (by omega)
  · intro y i
    rw [he]
    exact base_action u v m n p r k y i

theorem delta_coord (P : Params) (s : ℝ) (h : Pihat) (y₀ : H) (j : Fin 6) :
    E7.coord j.succ (trhDelta P s h (toE6 y₀)) =
      s⁻¹ * trhCfInv P (toE6 y₀) (toE6 ((h.1 : Equiv.Perm H) y₀)) j := by
  simp [trhDelta, E7.coord_ofFun, Fin.cons_succ]

theorem delta_b (P : Params) (s : ℝ) (h : Pihat) (y₀ : H) (i : Fin 4) :
    E7.coord (bIdx i) (trhDelta P s h (toE6 y₀)) =
      s⁻¹ * (coordL P (bIdx i) * (hY ((h.1 : Equiv.Perm H) y₀) (bIdx i) - hY y₀ (bIdx i))) := by
  have e : ∀ j : Fin 6, j.succ = bIdx i → E7.coord (bIdx i) (trhDelta P s h (toE6 y₀)) =
      s⁻¹ * trhCfInv P (toE6 y₀) (toE6 ((h.1 : Equiv.Perm H) y₀)) j := by
    intro j hj; rw [← hj]; exact delta_coord P s h y₀ j
  fin_cases i
  · rw [e 1 rfl]; simp [trhCfInv, coordL, bIdx, hY, toE6_1]
  · rw [e 2 rfl]; simp [trhCfInv, coordL, bIdx, hY, toE6_2]
  · rw [e 3 rfl]; simp [trhCfInv, coordL, bIdx, hY, toE6_3]
  · rw [e 4 rfl]; simp [trhCfInv, coordL, bIdx, hY, toE6_4]

theorem delta_base_aux (P : Params) {s : ℝ} (h : Pihat) (y₀ : H) (k : Fin 8) (γ : Fin 4 → ℤ)
    (hbase : ∀ (y : H) (i : Fin 4), hY ((h.1 : Equiv.Perm H) y) (bIdx i) =
        sgnR k (bIdx i) * hY y (bIdx i) + (2 * γ i + sK k i)) (i : Fin 4) :
    E7.coord (bIdx i) (trhDelta P s h (toE6 y₀)) =
      (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y₀ (bIdx i)) - coordL P (bIdx i) * hY y₀ (bIdx i) +
        coordL P (bIdx i) * (2 * γ i + sK k i)) / s := by
  rw [delta_b, hbase]; ring


theorem fib_shift (P : Params) (s : ℝ) (h h' : Pihat) (y₀ : H) (U V m n p r : ℤ) (k : Ix)
    (he : h.1 = L (gam U V m n p r) * Q k) (he' : h'.1 = L (gam 0 0 m n p r) * Q k) :
    E7.coord 1 (trhDelta P s h (toE6 y₀)) = E7.coord 1 (trhDelta P s h' (toE6 y₀)) + 2 * U * P.LT / s ∧
    E7.coord 6 (trhDelta P s h (toE6 y₀)) = E7.coord 6 (trhDelta P s h' (toE6 y₀)) + 2 * V * P.LT / s := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  constructor
  · rw [show (1 : Fin 7) = Fin.succ 0 from rfl, delta_coord, delta_coord, he, he']
    cases k <;> simp [trhCfInv, toE6_0, toE6_1, toE6_2, toE6_3, toE6_4, toE6_5, Q, sv, gA, gam, sv1, sv2, sv3] <;>
      field_simp <;> ring
  · rw [show (6 : Fin 7) = Fin.succ 5 from rfl, delta_coord, delta_coord, he, he']
    cases k <;> simp [trhCfInv, toE6_0, toE6_1, toE6_2, toE6_3, toE6_4, toE6_5, Q, sv, gA, gam, sv1, sv2, sv3] <;>
      field_simp <;> ring

theorem exists_pair (a b : ℝ) : ∃ U V : ℤ, (U - V) % 2 = 0 ∧ |(U : ℝ) - a| ≤ 1 ∧ |(V : ℝ) - b| ≤ 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  by_cases hp : (⌊a⌋ - ⌊b⌋) % 2 = 0
  · refine ⟨⌊a⌋, ⌊b⌋, hp, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  · refine ⟨⌊a⌋, ⌊b⌋ + 1, by omega, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

theorem abs_aux (c0 t : ℝ) (U : ℤ) {s LT : ℝ} (hs : 0 < s) (hT : 0 < LT)
    (hU : |(U : ℝ) - (t - c0) * s / (2 * LT)| ≤ 1) : |c0 + 2 * U * LT / s - t| ≤ 2 * LT / s := by
  have key : c0 + 2 * U * LT / s - t = (2 * LT / s) * ((U : ℝ) - (t - c0) * s / (2 * LT)) := by
    field_simp; ring
  rw [key, abs_mul, abs_of_pos (by positivity : 0 < 2 * LT / s)]
  nlinarith [abs_nonneg ((U : ℝ) - (t - c0) * s / (2 * LT)), (by positivity : 0 < 2 * LT / s)]

theorem realize_aux (P : Params) (y₀ : H) {s : ℝ} (hs : 0 < s) (g : AllowedMap)
    (hg : g ∈ inducedMaps P y₀ s) :
    ∃ (h : Pihat) (ε : Fin 7 → Bool), TrhSign P h ε ∧ g.A = signIso ε ∧
      (∀ i : Fin 4, E7.coord (bIdx i) (trhDelta P s h (toE6 y₀)) = E7.coord (bIdx i) g.b) ∧
      |E7.coord 1 (trhDelta P s h (toE6 y₀)) - E7.coord 1 g.b| ≤ 2 * P.LT / s ∧
      |E7.coord 6 (trhDelta P s h (toE6 y₀)) - E7.coord 6 g.b| ≤ 2 * P.LT / s := by
  obtain ⟨k, γ, he1, he2, hA, hb⟩ := hg
  obtain ⟨kx, rfl⟩ : ∃ kx : Ix, ixF kx = k := by
    fin_cases k
    · exact ⟨.i0, rfl⟩
    · exact ⟨.i3, rfl⟩
    · exact ⟨.i2, rfl⟩
    · exact ⟨.i1, rfl⟩
    · exact ⟨.i4, rfl⟩
    · exact ⟨.i7, rfl⟩
    · exact ⟨.i6, rfl⟩
    · exact ⟨.i5, rfl⟩
  have hn : (γ 0 - γ 2) % 2 = 0 := Int.even_iff.mp he1
  have hp : (γ 1 - γ 3) % 2 = 0 := Int.even_iff.mp he2
  have hLT := P.LT_pos
  set m := γ 0
  set n := γ 2
  set p := γ 1
  set r := γ 3
  -- the deck element with `U = V = 0`
  let mk : ∀ U V : ℤ, (U - V) % 2 = 0 → Pihat := fun U V hUV =>
    ⟨L (gam U V m n p r) * Q kx, Aset_subset_Pihat ⟨_, gam_mem hUV hn hp, kx, rfl⟩⟩
  let h0 := mk 0 0 (by norm_num)
  obtain ⟨U, V, hUV, hU, hV⟩ := exists_pair
    ((E7.coord 1 g.b - E7.coord 1 (trhDelta P s h0 (toE6 y₀))) * s / (2 * P.LT))
    ((E7.coord 6 g.b - E7.coord 6 (trhDelta P s h0 (toE6 y₀))) * s / (2 * P.LT))
  refine ⟨mk U V hUV, sgnV (ixF kx), trhSign_of_eq P _ (gam_mem hUV hn hp) kx rfl, hA, ?_, ?_, ?_⟩
  · intro i
    have hbase : ∀ (y : H) (i : Fin 4), hY (((mk U V hUV).1 : Equiv.Perm H) y) (bIdx i) =
        sgnR (ixF kx) (bIdx i) * hY y (bIdx i) + (2 * (![m, p, n, r] i : ℤ) + sK (ixF kx) i) :=
      fun y i => base_action U V m n p r kx y i
    rw [delta_base_aux P (mk U V hUV) y₀ (ixF kx) ![m, p, n, r] hbase i, hb i]
    fin_cases i <;> simp [m, n, p, r]
  · obtain ⟨f1, -⟩ := fib_shift P s (mk U V hUV) h0 y₀ U V m n p r kx rfl rfl
    rw [f1]
    exact abs_aux _ _ _ hs hLT hU
  · obtain ⟨-, f6⟩ := fib_shift P s (mk U V hUV) h0 y₀ U V m n p r kx rfl rfl
    rw [f6]
    exact abs_aux _ _ _ hs hLT hV

end TrhGroupAux
end Approx
end EinsteinSmallDiameter
