import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFieldsAux3

/-! The lemma NF4 `arrAllowed_L`: the allowed maps of the array model preserve the arrays. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace NearAux

/-- `Φ_F⁻¹ π Φ_F ∈ Π̂` for `π ∈ Π̂`. -/
theorem phi_conj_mem (F : Fam) {q : Equiv.Perm H} (hq : q ∈ Pihat) : (Phi F)⁻¹ * q * Phi F ∈ Pihat := by
  cases F
  · simpa [Phi] using hq
  · exact (Phi3_normalises.2.2 q hq).2
  · exact (Phi1_normalises.2.2 q hq).2
  · exact (Phi2_normalises.2.2 q hq).2

/-- Exponential coordinates `X + s v_H` of a model point. -/
noncomputable def Wv (fr : ArrFrame) (s : ℝ) (v : E7) : E6 := fr.X + s • v16 v

theorem Wv_apply (fr : ArrFrame) (s : ℝ) (v : E7) (a : Fin 6) :
    Wv fr s v a = fr.X a + s * E7.coord a.succ v := rfl

theorem xi_coord (fr : ArrFrame) (s : ℝ) (a : Fin 6) : E7.coord a.succ (arrXi fr s) = fr.X a / s := by
  simp [arrXi]

theorem mem_L_iff (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (v : E7) :
    (v ∈ ⋃ Q ∈ arrL P fr s, (Q : Set E7)) ↔
      ((Wv fr s v 3 = 0 ∧ Wv fr s v 4 = 0 ∧ ∃ j : ℤ, Wv fr s v 5 = 2 * j * P.LT) ∨
        (Wv fr s v 1 = 0 ∧ Wv fr s v 2 = 0 ∧ ∃ j : ℤ, Wv fr s v 5 = (2 * j + 1) * P.LT)) := by
  have hs' : s ≠ 0 := hs.ne'
  have x1 := xi_coord fr s 1
  have x2 := xi_coord fr s 2
  have x3 := xi_coord fr s 3
  have x4 := xi_coord fr s 4
  have x5 := xi_coord fr s 5
  simp only [Fin.succ_one_eq_two] at x1
  have own : ∀ j : ℤ, v ∈ arrOwn P fr s j ↔
      (Wv fr s v 3 = 0 ∧ Wv fr s v 4 = 0 ∧ Wv fr s v 5 = 2 * j * P.LT) := by
    intro j
    rw [arrOwn_mem]
    simp only [Wv_apply]
    have e4 : E7.coord 4 (arrXi fr s) = fr.X 3 / s := x3
    have e5 : E7.coord 5 (arrXi fr s) = fr.X 4 / s := x4
    have e6 : E7.coord 6 (arrXi fr s) = fr.X 5 / s := x5
    rw [e4, e5, e6]
    have c3 : (Fin.succ (3 : Fin 6)) = 4 := rfl
    have c4 : (Fin.succ (4 : Fin 6)) = 5 := rfl
    have c5 : (Fin.succ (5 : Fin 6)) = 6 := rfl
    rw [c3, c4, c5]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]; field_simp; ring
      · rw [h2]; field_simp; ring
      · rw [h3]; field_simp; ring
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · field_simp; linarith
      · field_simp; linarith
      · field_simp; linarith
  have par : ∀ j : ℤ, v ∈ arrPar P fr s j ↔
      (Wv fr s v 1 = 0 ∧ Wv fr s v 2 = 0 ∧ Wv fr s v 5 = (2 * j + 1) * P.LT) := by
    intro j
    rw [arrPar_mem]
    simp only [Wv_apply]
    have e2 : E7.coord 2 (arrXi fr s) = fr.X 1 / s := x1
    have e3 : E7.coord 3 (arrXi fr s) = fr.X 2 / s := x2
    have e6 : E7.coord 6 (arrXi fr s) = fr.X 5 / s := x5
    rw [e2, e3, e6]
    have c1 : (Fin.succ (1 : Fin 6)) = 2 := rfl
    have c2 : (Fin.succ (2 : Fin 6)) = 3 := rfl
    have c5 : (Fin.succ (5 : Fin 6)) = 6 := rfl
    rw [c1, c2, c5]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]; field_simp; ring
      · rw [h2]; field_simp; ring
      · rw [h3]; field_simp; ring
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · field_simp; linarith
      · field_simp; linarith
      · field_simp; linarith
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    rcases hQ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := (own j).1 hv
      exact Or.inl ⟨h1, h2, j, h3⟩
    · obtain ⟨h1, h2, h3⟩ := (par j).1 hv
      exact Or.inr ⟨h1, h2, j, h3⟩
  · rintro (⟨h1, h2, j, h3⟩ | ⟨h1, h2, j, h3⟩)
    · exact ⟨arrOwn P fr s j, Or.inl ⟨j, rfl⟩, (own j).2 ⟨h1, h2, h3⟩⟩
    · exact ⟨arrPar P fr s j, Or.inr ⟨j, rfl⟩, (par j).2 ⟨h1, h2, h3⟩⟩

theorem sgn_pm (s : Fin 7 → Bool) (i : Fin 7) : GroupAux.sgn s i = 1 ∨ GroupAux.sgn s i = -1 := by
  unfold GroupAux.sgn; split_ifs <;> simp

theorem pm_zero {d : ℝ} (hd : d = 1 ∨ d = -1) (x : ℝ) : d * x + 0 = 0 ↔ x = 0 := by
  rcases hd with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem own5 {d : ℝ} (hd : d = 1 ∨ d = -1) (N : ℤ) (T : ℝ) (hT : T ≠ 0) (x : ℝ) :
    (∃ j : ℤ, d * x + 2 * N * T = 2 * j * T) ↔ ∃ j : ℤ, x = 2 * j * T := by
  rcases hd with rfl | rfl
  · constructor
    · rintro ⟨j, hj⟩; exact ⟨j - N, by push_cast; linarith⟩
    · rintro ⟨j, hj⟩; exact ⟨j + N, by push_cast; linarith⟩
  · constructor
    · rintro ⟨j, hj⟩; exact ⟨N - j, by push_cast; linarith⟩
    · rintro ⟨j, hj⟩; exact ⟨N - j, by push_cast; linarith⟩

theorem par5 {d : ℝ} (hd : d = 1 ∨ d = -1) (N : ℤ) (T : ℝ) (hT : T ≠ 0) (x : ℝ) :
    (∃ j : ℤ, d * x + 2 * N * T = (2 * j + 1) * T) ↔ ∃ j : ℤ, x = (2 * j + 1) * T := by
  rcases hd with rfl | rfl
  · constructor
    · rintro ⟨j, hj⟩; exact ⟨j - N, by push_cast; linarith⟩
    · rintro ⟨j, hj⟩; exact ⟨j + N, by push_cast; linarith⟩
  · constructor
    · rintro ⟨j, hj⟩; exact ⟨N - j - 1, by push_cast; linarith⟩
    · rintro ⟨j, hj⟩; exact ⟨N - j - 1, by push_cast; linarith⟩

/-- Core: an allowed map of the array model maps `L` into `L` pointwise-iff. -/
theorem allowed_iff (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (g : AllowedMap)
    (hg : g ∈ arrAllowed P fr s) (v : E7) :
    v ∈ (⋃ Q ∈ arrL P fr s, (Q : Set E7)) ↔ g.toFun v ∈ (⋃ Q ∈ arrL P fr s, (Q : Set E7)) := by
  obtain ⟨⟨k', hA⟩, h, hh, hind⟩ := hg
  have hs' : s ≠ 0 := hs.ne'
  -- the conjugated deck element
  have hh' := phi_conj_mem fr.F hh
  obtain ⟨γ, hγ, k, hdec⟩ := (lem_groups_c_decomposition.1 _ hh')
  -- signs and shifts
  set δ : Fin 6 → ℝ := fun a => GroupAux.sgn (sgnV k') a.succ with hδ
  set c : Fin 6 → ℝ := fun a => fr.X a - δ a * fr.X a + s * E7.coord a.succ g.b with hc
  have hW : ∀ w : Fin 6 → ℝ, True := fun _ => trivial
  have hWg : ∀ u : E7, Wv fr s (g.toFun u) = WithLp.toLp 2 (fun a => δ a * Wv fr s u a + c a) := by
    intro u
    ext a
    simp only [Wv_apply, AllowedMap.toFun, hA, map_add, GroupAux.coord_signIso, hδ, hc]
    show fr.X a + s * (GroupAux.sgn (sgnV k') a.succ * E7.coord a.succ u + E7.coord a.succ g.b) = _
    ring
  -- the induced identity in exponential coordinates
  have hind' : ∀ u : E7, (L γ * L (sv k) * ofAut (gA k)) (hExpAt P fr.o (Wv fr s u)) =
      hExpAt P fr.o (Wv fr s (g.toFun u)) := by
    intro u
    rw [← hdec]
    have := hind u
    simp only [arrPt] at this
    have e : (Phi fr.F)⁻¹ * h * Phi fr.F = (Phi fr.F)⁻¹ * h * Phi fr.F := rfl
    show (Phi fr.F)⁻¹ (h (Phi fr.F (hExpAt P fr.o (fr.X + s • v16 u)))) = hExpAt P fr.o (fr.X + s • v16 (g.toFun u))
    rw [this]
    simp [Wv]
  have hex : ∀ w : E6, ∃ u : E7, Wv fr s u = w := by
    intro w
    refine ⟨E7.ofFun (Fin.cons 0 (fun a : Fin 6 => (w a - fr.X a) / s)), ?_⟩
    ext a
    rw [Wv_apply]
    simp only [E7.coord_ofFun, Fin.cons_succ]
    field_simp
    ring
  have hsh := key_shift P fr.o k γ hγ δ c ⟨fr.a₀, by simp [ArrFrame.o]⟩ ⟨fr.b₀, by simp [ArrFrame.o]⟩
    ⟨fr.c₀, by simp [ArrFrame.o]⟩ (by
      intro w
      obtain ⟨u, rfl⟩ := hex w
      rw [hind' u, hWg u])
  obtain ⟨c1, c2, c3, c4, N, c5⟩ := hsh
  have hWa : ∀ a, Wv fr s (g.toFun v) a = δ a * Wv fr s v a + c a := fun a => by rw [hWg]
  have d3 : δ 3 = 1 ∨ δ 3 = -1 := sgn_pm _ _
  have d4 : δ 4 = 1 ∨ δ 4 = -1 := sgn_pm _ _
  have d1 : δ 1 = 1 ∨ δ 1 = -1 := sgn_pm _ _
  have d2 : δ 2 = 1 ∨ δ 2 = -1 := sgn_pm _ _
  have d5 : δ 5 = 1 ∨ δ 5 = -1 := sgn_pm _ _
  rw [mem_L_iff P fr s hs, mem_L_iff P fr s hs, hWa 1, hWa 2, hWa 3, hWa 4, hWa 5, c1, c2, c3, c4, c5]
  rw [pm_zero d1, pm_zero d2, pm_zero d3, pm_zero d4, own5 d5 N P.LT P.LT_pos.ne', par5 d5 N P.LT P.LT_pos.ne']

theorem arrAllowed_L' (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) :
    ∀ g ∈ arrAllowed P fr s,
      g.toFun '' (⋃ Q ∈ arrL P fr s, (Q : Set E7)) = ⋃ Q ∈ arrL P fr s, (Q : Set E7) := by
  intro g hg
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (allowed_iff P fr s hs g hg v).1 hv
  · intro hx
    have hx' : g.toFun (g.A.symm (x - g.b)) = x := by simp [AllowedMap.toFun]
    refine ⟨g.A.symm (x - g.b), (allowed_iff P fr s hs g hg _).2 (by rw [hx']; exact hx), hx'⟩

end NearAux
end Approx
end EinsteinSmallDiameter
