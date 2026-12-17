import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGeom
import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFieldsAux4
import EinsteinSmallDiameter.Approx.AtlasModelsLeavesGroupAux3

/-! Lemma D1 `tra_sign_char`: sign patterns fixing `φ₀`, the table of the eight `gA k`, and the
base signs of an induced identity. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

namespace TraGroupAux

open GroupAux

/-- `φ₀` is nonzero on the monomial triples. -/
theorem stdPhi_mono_ne (a : Fin 7) :
    stdPhi ![E7.e (mono a 0), E7.e (mono a 1), E7.e (mono a 2)] ≠ 0 := by
  rw [stdPhi_eq]
  fin_cases a <;>
  · simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.neg_apply, kbStd_eq, elemForm_basis]
    simp [mono, detInt, ind]

/-- Bool form of the seven sign conditions of a `φ₀`-preserving sign isometry. -/
theorem fix_phi_bool (ε : Fin 7 → Bool)
    (h : pullAlt ((signIso ε).toContinuousLinearEquiv : E7 →L[ℝ] E7) stdPhi = stdPhi) :
    xor (ε 0) (xor (ε 1) (ε 6)) = false ∧ xor (ε 0) (xor (ε 2) (ε 4)) = false ∧
    xor (ε 0) (xor (ε 3) (ε 5)) = false ∧ xor (ε 1) (xor (ε 2) (ε 3)) = false ∧
    xor (ε 1) (xor (ε 4) (ε 5)) = false ∧ xor (ε 3) (xor (ε 4) (ε 6)) = false ∧
    xor (ε 2) (xor (ε 5) (ε 6)) = false := by
  have key : ∀ a : Fin 7, xor (ε (mono a 0)) (xor (ε (mono a 1)) (ε (mono a 2))) = false := by
    intro a
    have hv := inv_vanish stdPhi ε h (mono a 0) (mono a 1) (mono a 2)
    have hne := stdPhi_mono_ne a
    by_contra hx
    have hx' : xor (ε (mono a 0)) (xor (ε (mono a 1)) (ε (mono a 2))) = true := by
      simpa using hx
    have := sgn_xor ε _ _ _ hx'
    rw [this] at hv
    apply hne
    linarith
  exact ⟨key 0, key 1, key 2, key 3, key 4, key 5, key 6⟩

/-- Signs of the eight `gA k` on `y₂..y₅` as Booleans (`true = -1`). -/
def bTab : Ix → Fin 4 → Bool
  | .i0 => ![false, false, false, false]
  | .i1 => ![true, false, true, false]
  | .i2 => ![false, true, false, true]
  | .i3 => ![true, true, true, true]
  | .i4 => ![false, false, true, true]
  | .i5 => ![true, false, false, true]
  | .i6 => ![false, true, true, false]
  | .i7 => ![true, true, false, false]

/-- Real signs of the eight `gA k` on `y₁..y₆`. -/
def eTab : Ix → Fin 6 → ℝ
  | .i0 => ![1, 1, 1, 1, 1, 1]
  | .i1 => ![-1, -1, 1, -1, 1, -1]
  | .i2 => ![-1, 1, -1, 1, -1, -1]
  | .i3 => ![1, -1, -1, -1, -1, 1]
  | .i4 => ![1, 1, 1, -1, -1, -1]
  | .i5 => ![-1, -1, 1, 1, -1, 1]
  | .i6 => ![-1, 1, -1, -1, 1, 1]
  | .i7 => ![1, -1, -1, 1, 1, -1]

theorem gA_tab (k : Ix) (y : H) :
    gA k y = ⟨eTab k 0 * y.y1, eTab k 1 * y.y2, eTab k 2 * y.y3, eTab k 3 * y.y4, eTab k 4 * y.y5,
      eTab k 5 * y.y6⟩ := by
  cases k <;> ext <;> simp [gA, eTab]

theorem eTab_pm (k : Ix) (j : Fin 6) : eTab k j = 1 ∨ eTab k j = -1 := by
  cases k <;> fin_cases j <;> simp [eTab]

theorem eTab_bTab (k : Ix) (j : Fin 4) : eTab k j.succ.castSucc = if bTab k j then -1 else 1 := by
  cases k <;> fin_cases j <;> simp [eTab, bTab]

theorem sgn_inj {ε : Fin 7 → Bool} {i : Fin 7} {b : Bool} (h : sgn ε i = if b then -1 else 1) : ε i = b := by
  unfold sgn at h
  cases hε : ε i <;> cases b <;> simp [hε] at h ⊢ <;> norm_num at h

/-- The combinatorial core: a `φ₀`-preserving sign pattern with the base signs of `gA k` has circle sign `+` iff
`k` is low (`k ∈ Π`). -/
theorem comb (k : Ix) (ε : Fin 7 → Bool)
    (hc : xor (ε 0) (xor (ε 1) (ε 6)) = false ∧ xor (ε 0) (xor (ε 2) (ε 4)) = false ∧
      xor (ε 0) (xor (ε 3) (ε 5)) = false ∧ xor (ε 1) (xor (ε 2) (ε 3)) = false ∧
      xor (ε 1) (xor (ε 4) (ε 5)) = false ∧ xor (ε 3) (xor (ε 4) (ε 6)) = false ∧
      xor (ε 2) (xor (ε 5) (ε 6)) = false)
    (h2 : ε 2 = bTab k 0) (h3 : ε 3 = bTab k 1) (h4 : ε 4 = bTab k 2) (h5 : ε 5 = bTab k 3) :
    ε 0 = !(k.low) := by
  have : ∀ ε : Fin 7 → Bool,
      (xor (ε 0) (xor (ε 1) (ε 6)) = false ∧ xor (ε 0) (xor (ε 2) (ε 4)) = false ∧
      xor (ε 0) (xor (ε 3) (ε 5)) = false ∧ xor (ε 1) (xor (ε 2) (ε 3)) = false ∧
      xor (ε 1) (xor (ε 4) (ε 5)) = false ∧ xor (ε 3) (xor (ε 4) (ε 6)) = false ∧
      xor (ε 2) (xor (ε 5) (ε 6)) = false) →
      (ε 2 = bTab k 0 ∧ ε 3 = bTab k 1 ∧ ε 4 = bTab k 2 ∧ ε 5 = bTab k 3) → ε 0 = !(k.low) := by
    cases k <;> decide +kernel
  exact this ε hc ⟨h2, h3, h4, h5⟩

theorem key_sign (P : Params) (o : H) (k : Ix) (γ : H) (δ c : Fin 6 → ℝ)
    (h : ∀ w : E6, (L γ * L (sv k) * ofAut (gA k)) (hExpAt P o w) =
      hExpAt P o (WithLp.toLp 2 fun a => δ a * w a + c a)) :
    δ 1 = eTab k 1 ∧ δ 2 = eTab k 2 ∧ δ 3 = eTab k 3 ∧ δ 4 = eTab k 4 := by
  obtain ⟨a, b, s1, s2, s3, s4, s5, s6⟩ := NearAux.sv_form k
  have hL2' : P.L2⁻¹ ≠ 0 := inv_ne_zero P.L2_pos.ne'
  have hL3' : P.L3⁻¹ ≠ 0 := inv_ne_zero P.L3_pos.ne'
  have E := NearAux.coord_eqs P o k γ δ c _ _ _ _ _ _ (gA_tab k) a b s1 s2 s3 s4 s5 s6 h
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (eTab k 1 - δ 1) * P.L2⁻¹ = 0 := by linear_combination u2 - p2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL2'
  · have : (eTab k 2 - δ 2) * P.L3⁻¹ = 0 := by linear_combination v3 - p3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL3'
  · have : (eTab k 3 - δ 3) * P.L2⁻¹ = 0 := by linear_combination w4 - p4
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL2'
  · have : (eTab k 4 - δ 4) * P.L3⁻¹ = 0 := by linear_combination x5 - p5
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hL3'

/-- Conjugation by `Φ_F` preserves `Π` in both directions. -/
theorem phi_conj_Pi (F : Fam) (q : Equiv.Perm H) :
    (Phi F)⁻¹ * q * Phi F ∈ Pi ↔ q ∈ Pi := by
  have key : ∀ (hN : ∀ x ∈ Pi, Phi F * x * (Phi F)⁻¹ ∈ Pi ∧ (Phi F)⁻¹ * x * Phi F ∈ Pi),
      (Phi F)⁻¹ * q * Phi F ∈ Pi ↔ q ∈ Pi := by
    intro hN
    refine ⟨fun hq => ?_, fun hq => (hN q hq).2⟩
    have := (hN _ hq).1
    simpa [mul_assoc] using this
  cases F
  · simp [Phi]
  · exact key Phi3_normalises.2.1
  · exact key Phi1_normalises.2.1
  · exact key Phi2_normalises.2.1

theorem sign_char (P : Params) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (h : Pihat)
    (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (hh : ∀ z : E7, (h.1 : Equiv.Perm H) (arrPt P fr s z) = arrPt P fr s (g.toFun z)) :
    (((wPihat h : ℤˣ) : ℤ) : ℝ) = GroupAux.sgn ε 0 := by
  have hs' : s ≠ 0 := hs.ne'
  have hh' := NearAux.phi_conj_mem fr.F h.2
  obtain ⟨γ, hγ, k, hdec⟩ := (lem_groups_c_decomposition.1 _ hh')
  set δ : Fin 6 → ℝ := fun a => GroupAux.sgn ε a.succ with hδ
  set c : Fin 6 → ℝ := fun a => fr.X a - δ a * fr.X a + s * E7.coord a.succ g.b with hc
  have hWg : ∀ u : E7, NearAux.Wv fr s (g.toFun u) =
      WithLp.toLp 2 (fun a => δ a * NearAux.Wv fr s u a + c a) := by
    intro u
    ext a
    simp only [NearAux.Wv_apply, AllowedMap.toFun, hg, map_add, GroupAux.coord_signIso, hδ, hc]
    show fr.X a + s * (GroupAux.sgn ε a.succ * E7.coord a.succ u + E7.coord a.succ g.b) = _
    ring
  have hind' : ∀ u : E7, (L γ * L (sv k) * ofAut (gA k)) (hExpAt P fr.o (NearAux.Wv fr s u)) =
      hExpAt P fr.o (NearAux.Wv fr s (g.toFun u)) := by
    intro u
    rw [← hdec]
    have := hh u
    simp only [arrPt] at this
    show (Phi fr.F)⁻¹ ((h.1 : Equiv.Perm H) (Phi fr.F (hExpAt P fr.o (fr.X + s • v16 u)))) =
      hExpAt P fr.o (fr.X + s • v16 (g.toFun u))
    rw [this]
    simp [NearAux.Wv]
  have hex : ∀ w : E6, ∃ u : E7, NearAux.Wv fr s u = w := by
    intro w
    refine ⟨E7.ofFun (Fin.cons 0 (fun a : Fin 6 => (w a - fr.X a) / s)), ?_⟩
    ext a
    rw [NearAux.Wv_apply]
    simp only [E7.coord_ofFun, Fin.cons_succ]
    field_simp
    ring
  obtain ⟨d1, d2, d3, d4⟩ := key_sign P fr.o k γ δ c (by
    intro w
    obtain ⟨u, rfl⟩ := hex w
    rw [hind' u, hWg u])
  have b1 := sgn_inj (ε := ε) (i := 2) (b := bTab k 0) (by
    have := eTab_bTab k 0
    rw [← this]; exact d1)
  have b2 := sgn_inj (ε := ε) (i := 3) (b := bTab k 1) (by
    have := eTab_bTab k 1
    rw [← this]; exact d2)
  have b3 := sgn_inj (ε := ε) (i := 4) (b := bTab k 2) (by
    have := eTab_bTab k 2
    rw [← this]; exact d3)
  have b4 := sgn_inj (ε := ε) (i := 5) (b := bTab k 3) (by
    have := eTab_bTab k 3
    rw [← this]; exact d4)
  have hfix := g.fix_phi
  rw [hg] at hfix
  have hε0 := comb k ε (fix_phi_bool ε hfix) b1 b2 b3 b4
  have hmem : h.1 ∈ Pi ↔ (Phi fr.F)⁻¹ * h.1 * Phi fr.F ∈ Pi := (phi_conj_Pi fr.F h.1).symm
  have hlow := lem_groups_c_decomposition
  by_cases hk : k.low = true
  · have hPi : (Phi fr.F)⁻¹ * h.1 * Phi fr.F ∈ Pi := by
      rw [hdec]; exact hlow.2.2.2.1 γ hγ k hk
    have : wPihat h = 1 := by simp [wPihat, hmem.2 hPi]
    rw [this]
    have : ε 0 = false := by rw [hε0, hk]; rfl
    simp [GroupAux.sgn, this]
  · have hk' : k.low = false := by simpa using hk
    have hPi : (Phi fr.F)⁻¹ * h.1 * Phi fr.F ∉ Pi := by
      rw [hdec]; exact (hlow.2.2.2.2 γ hγ k hk').2
    have hnot : h.1 ∉ Pi := fun x => hPi (hmem.1 x)
    have : wPihat h = -1 := by simp [wPihat, hnot]
    rw [this]
    have : ε 0 = true := by rw [hε0, hk']; rfl
    simp [GroupAux.sgn, this]

end TraGroupAux
end Approx
end EinsteinSmallDiameter
