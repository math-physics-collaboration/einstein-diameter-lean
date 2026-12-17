import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGroupAux1

/-! Lemma D2 `tra_deck_window`, algebraic half: a deck element `L_γ L_{s_k} g_k` whose base action
fixes the base point of `o` acts on exponential coordinates around `o` by a sign matrix plus a central shift. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

namespace TraGroupAux

open GroupAux

theorem eTab_rel (k : Ix) : eTab k 0 = eTab k 1 * eTab k 2 ∧ eTab k 0 = eTab k 3 * eTab k 4 ∧
    eTab k 5 = eTab k 2 * eTab k 3 ∧ eTab k 5 = eTab k 1 * eTab k 4 := by
  cases k <;> simp [eTab]

/-- The group-law computation, with abstract signs. -/
theorem alg_core (P : Params) (o : H) (γ : H) (a b : ℤ) (e1 e2 e3 e4 e5 e6 : ℝ)
    (r1 : e1 = e2 * e3) (r2 : e1 = e4 * e5) (r3 : e6 = e3 * e4) (r4 : e6 = e2 * e5)
    (hL2 : P.L2 ≠ 0) (hL3 : P.L3 ≠ 0) (hLT : P.LT ≠ 0)
    (d2 : γ.y2 + 2 * a + e2 * o.y2 = o.y2) (d3 : γ.y3 + 2 * b + e3 * o.y3 = o.y3)
    (d4 : γ.y4 + e4 * o.y4 = o.y4) (d5 : γ.y5 + e5 * o.y5 = o.y5)
    (w : E6) (c0 c5 : ℝ)
    (hc0 : c0 = P.LT * (γ.y1 + (e1 * o.y1 + (2 * a) * (e3 * o.y3)) + γ.y2 * (2 * b + e3 * o.y3) + γ.y4 * (e5 * o.y5) - o.y1))
    (hc5 : c5 = P.LT * (γ.y6 + (e6 * o.y6 + (2 * a) * (e5 * o.y5) + (2 * b) * (e4 * o.y4)) + γ.y2 * (e5 * o.y5) +
      γ.y3 * (e4 * o.y4) - o.y6)) :
    let x1 := o.y1 + w 0 / P.LT + (w 2 / P.L3) * (o.y2 + w 1 / (2 * P.L2)) + (w 4 / P.L3) * (o.y4 + w 3 / (2 * P.L2))
    let x2 := o.y2 + w 1 / P.L2
    let x3 := o.y3 + w 2 / P.L3
    let x4 := o.y4 + w 3 / P.L2
    let x5 := o.y5 + w 4 / P.L3
    let x6 := o.y6 + w 5 / P.LT + (w 3 / P.L2) * (o.y3 + w 2 / (2 * P.L3)) + (w 4 / P.L3) * (o.y2 + w 1 / (2 * P.L2))
    γ.y1 + (e1 * x1 + (2 * a) * (e3 * x3)) + γ.y2 * (2 * b + e3 * x3) + γ.y4 * (e5 * x5) =
      o.y1 + (e1 * w 0 + c0) / P.LT + ((e3 * w 2) / P.L3) * (o.y2 + (e2 * w 1) / (2 * P.L2)) +
        ((e5 * w 4) / P.L3) * (o.y4 + (e4 * w 3) / (2 * P.L2)) ∧
    γ.y2 + (2 * a + e2 * x2) = o.y2 + (e2 * w 1) / P.L2 ∧
    γ.y3 + (2 * b + e3 * x3) = o.y3 + (e3 * w 2) / P.L3 ∧
    γ.y4 + (e4 * x4) = o.y4 + (e4 * w 3) / P.L2 ∧
    γ.y5 + (e5 * x5) = o.y5 + (e5 * w 4) / P.L3 ∧
    γ.y6 + (e6 * x6 + (2 * a) * (e5 * x5) + (2 * b) * (e4 * x4)) + γ.y2 * (e5 * x5) + γ.y3 * (e4 * x4) =
      o.y6 + (e6 * w 5 + c5) / P.LT + ((e4 * w 3) / P.L2) * (o.y3 + (e3 * w 2) / (2 * P.L3)) +
        ((e5 * w 4) / P.L3) * (o.y2 + (e2 * w 1) / (2 * P.L2)) := by
  subst r1 r3
  intro x1 x2 x3 x4 x5 x6
  have g2 : γ.y2 = o.y2 - e2 * o.y2 - 2 * a := by linarith
  have g3 : γ.y3 = o.y3 - e3 * o.y3 - 2 * b := by linarith
  have g4 : γ.y4 = o.y4 - e4 * o.y4 := by linarith
  have g5 : γ.y5 = o.y5 - e5 * o.y5 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; simp only [x1, x3, x5, g2, g4, g5]; field_simp
    linear_combination (P.LT * w 4 * w 3 + 2 * P.LT * P.L2 * w 4 * o.y4) * r2
  · simp only [x2, g2]; field_simp; ring
  · simp only [x3, g3]; field_simp; ring
  · simp only [x4, g4]; field_simp; ring
  · simp only [x5, g5]; field_simp; ring
  · rw [hc5]; simp only [x4, x5, x6, g2, g3]; field_simp
    linear_combination (2 * P.LT * P.L2 * w 4 * o.y2 + P.LT * w 4 * w 1) * r4

/-- The class `k : Ix` as an index of `signVecs`/`sgnV`. -/
def ixF : Ix → Fin 8
  | .i0 => 0 | .i1 => 3 | .i2 => 2 | .i3 => 1 | .i4 => 4 | .i5 => 7 | .i6 => 6 | .i7 => 5

theorem sgnV_ixF (k : Ix) (j : Fin 6) : GroupAux.sgn (sgnV (ixF k)) j.succ = eTab k j := by
  cases k <;> fin_cases j <;> simp [ixF, sgnV, signVecs, GroupAux.sgn, eTab]

theorem sgnV_mem (kk : Fin 8) : sgnV kk ∈ signVecs := by
  unfold sgnV
  fin_cases kk <;> simp [signVecs]

/-- Identity in exponential coordinates for a deck element with fixed base point: the central shift. -/
theorem deck_exp (P : Params) (o : H) (k : Ix) (γ : H)
    (f2 : ((L γ * L (sv k) * ofAut (gA k)) o).y2 = o.y2) (f3 : ((L γ * L (sv k) * ofAut (gA k)) o).y3 = o.y3)
    (f4 : ((L γ * L (sv k) * ofAut (gA k)) o).y4 = o.y4) (f5 : ((L γ * L (sv k) * ofAut (gA k)) o).y5 = o.y5) :
    ∃ c : Fin 6 → ℝ, c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧
      ∀ w : E6, (L γ * L (sv k) * ofAut (gA k)) (hExpAt P o w) =
        hExpAt P o (WithLp.toLp 2 fun a => eTab k a * w a + c a) := by
  obtain ⟨a, b, s1, s2, s3, s4, s5, s6⟩ := NearAux.sv_form k
  obtain ⟨r1, r2, r3, r4⟩ := eTab_rel k
  have hL2 := P.L2_pos.ne'
  have hL3 := P.L3_pos.ne'
  have hLT := P.LT_pos.ne'
  simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gA_tab, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5,
    s2, s3, s4, s5] at f2 f3 f4 f5
  have d2 : γ.y2 + 2 * a + eTab k 1 * o.y2 = o.y2 := by linarith
  have d3 : γ.y3 + 2 * b + eTab k 2 * o.y3 = o.y3 := by linarith
  have d4 : γ.y4 + eTab k 3 * o.y4 = o.y4 := by linarith
  have d5 : γ.y5 + eTab k 4 * o.y5 = o.y5 := by linarith
  set e1 := eTab k 0
  set e2 := eTab k 1
  set e3 := eTab k 2
  set e4 := eTab k 3
  set e5 := eTab k 4
  set e6 := eTab k 5
  refine ⟨![P.LT * (γ.y1 + (e1 * o.y1 + (2 * a) * (e3 * o.y3)) + γ.y2 * (2 * b + e3 * o.y3) + γ.y4 * (e5 * o.y5) - o.y1),
    0, 0, 0, 0, P.LT * (γ.y6 + (e6 * o.y6 + (2 * a) * (e5 * o.y5) + (2 * b) * (e4 * o.y4)) + γ.y2 * (e5 * o.y5) +
      γ.y3 * (e4 * o.y4) - o.y6)], rfl, rfl, rfl, rfl, ?_⟩
  intro w
  have K := alg_core P o γ a b e1 e2 e3 e4 e5 e6 r1 r2 r3 r4 hL2 hL3 hLT d2 d3 d4 d5 w _ _ rfl rfl
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := K
  ext
  · simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gA_tab, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, NearAux.hExpAt_y1, NearAux.hExpAt_y2,
      NearAux.hExpAt_y3, NearAux.hExpAt_y4, NearAux.hExpAt_y5, s1, s2, s3, s4, s5, s6]
    simpa using k1
  · simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gA_tab, H.mul_y2, NearAux.hExpAt_y2, s1, s2, s3, s4, s5, s6]
    simpa using k2
  · simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gA_tab, H.mul_y3, NearAux.hExpAt_y3, s1, s2, s3, s4, s5, s6]
    simpa using k3
  · simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gA_tab, H.mul_y4, NearAux.hExpAt_y4, s1, s2, s3, s4, s5, s6]
    simpa using k4
  · simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gA_tab, H.mul_y5, NearAux.hExpAt_y5, s1, s2, s3, s4, s5, s6]
    simpa using k5
  · simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gA_tab, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, NearAux.hExpAt_y2, NearAux.hExpAt_y3,
      NearAux.hExpAt_y4, NearAux.hExpAt_y5, NearAux.hExpAt_y6, s1, s2, s3, s4, s5, s6]
    simpa using k6

/-- **D2, algebraic half.** A deck element whose conjugate by `Φ_F` fixes the base point of `o` induces a sign-matrix
map on the array coordinates. -/
theorem deck_of_basefix (P : Params) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (h : Pihat)
    (f2 : (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y2 = fr.o.y2)
    (f3 : (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y3 = fr.o.y3)
    (f4 : (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y4 = fr.o.y4)
    (f5 : (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y5 = fr.o.y5) :
    ∃ (g : AllowedMap) (kk : Fin 8), g.A = signIso (sgnV kk) ∧
      ∀ u : E7, (h.1 : Equiv.Perm H) (arrPt P fr s u) = arrPt P fr s (g.toFun u) := by
  have hs' : s ≠ 0 := hs.ne'
  have hh' := NearAux.phi_conj_mem fr.F h.2
  obtain ⟨γ, hγ, k, hdec⟩ := (lem_groups_c_decomposition.1 _ hh')
  rw [hdec] at f2 f3 f4 f5
  obtain ⟨c, c1, c2, c3, c4, hexp⟩ := deck_exp P fr.o k γ f2 f3 f4 f5
  refine ⟨⟨signIso (sgnV (ixF k)),
    E7.ofFun (Fin.cons 0 (fun a : Fin 6 => (c a - fr.X a + eTab k a * fr.X a) / s)),
    fix_phi_diag _ (sgnV_mem _)⟩, ixF k, rfl, ?_⟩
  intro u
  have hWg : NearAux.Wv fr s (AllowedMap.toFun ⟨signIso (sgnV (ixF k)),
      E7.ofFun (Fin.cons 0 (fun a : Fin 6 => (c a - fr.X a + eTab k a * fr.X a) / s)),
      fix_phi_diag _ (sgnV_mem _)⟩ u) = WithLp.toLp 2 (fun a => eTab k a * NearAux.Wv fr s u a + c a) := by
    ext a
    simp only [NearAux.Wv_apply, AllowedMap.toFun, map_add, GroupAux.coord_signIso, sgnV_ixF, E7.coord_ofFun,
      Fin.cons_succ]
    field_simp
    ring
  have hconj : (h.1 : Equiv.Perm H) (Phi fr.F (hExpAt P fr.o (NearAux.Wv fr s u))) =
      Phi fr.F (hExpAt P fr.o (NearAux.Wv fr s (AllowedMap.toFun ⟨signIso (sgnV (ixF k)),
        E7.ofFun (Fin.cons 0 (fun a : Fin 6 => (c a - fr.X a + eTab k a * fr.X a) / s)),
        fix_phi_diag _ (sgnV_mem _)⟩ u))) := by
    rw [hWg, ← hexp]
    have : (Phi fr.F)⁻¹ ((h.1 : Equiv.Perm H) (Phi fr.F (hExpAt P fr.o (NearAux.Wv fr s u)))) =
        (L γ * L (sv k) * ofAut (gA k)) (hExpAt P fr.o (NearAux.Wv fr s u)) := by
      rw [← hdec]; simp
    rw [← this]; simp
  exact hconj

end TraGroupAux
end Approx
end EinsteinSmallDiameter
