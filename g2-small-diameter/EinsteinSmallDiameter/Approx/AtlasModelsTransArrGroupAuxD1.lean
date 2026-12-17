import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGroupAux3
import EinsteinSmallDiameter.Approx.AtlasModelsArrGeomAux4

/-! Lemma D2b `tra_window_basefix`: the base shifts `d_i` of `Φ_F⁻¹ h Φ_F` at `o` vanish.
Pure part: `d_i ∈ 2ℤ` with the parity table of `Γ`, `sv k`, `o`; bounds from the window; frame bound `|X₃|,|X₄| ≤ s`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

namespace TraD2b

open TraGroupAux GroupAux

/-- Translation labels of `sv k`. -/
def aT : Ix → ℤ
  | .i0 => 0 | .i1 => 0 | .i2 => 1 | .i3 => -1 | .i4 => 0 | .i5 => 0 | .i6 => 1 | .i7 => -1

def bT : Ix → ℤ
  | .i0 => 0 | .i1 => 1 | .i2 => 0 | .i3 => 1 | .i4 => 0 | .i5 => 1 | .i6 => 0 | .i7 => 1

/-- Integer signs of `gA k` on `y¹..y⁶` (same as `eTab`). -/
def eZ : Ix → Fin 6 → ℤ
  | .i0 => ![1, 1, 1, 1, 1, 1]
  | .i1 => ![-1, -1, 1, -1, 1, -1]
  | .i2 => ![-1, 1, -1, 1, -1, -1]
  | .i3 => ![1, -1, -1, -1, -1, 1]
  | .i4 => ![1, 1, 1, -1, -1, -1]
  | .i5 => ![-1, -1, 1, 1, -1, 1]
  | .i6 => ![-1, 1, -1, -1, 1, 1]
  | .i7 => ![1, -1, -1, 1, 1, -1]

theorem eTab_cast (k : Ix) (j : Fin 6) : eTab k j = (eZ k j : ℝ) := by
  cases k <;> fin_cases j <;> simp [eTab, eZ]

theorem sv_tab (k : Ix) : (sv k).y1 = 0 ∧ (sv k).y2 = 2 * (aT k : ℝ) ∧ (sv k).y3 = 2 * (bT k : ℝ) ∧
    (sv k).y4 = 0 ∧ (sv k).y5 = 0 ∧ (sv k).y6 = 0 := by
  cases k <;> simp [sv, sv1, sv2, sv3, aT, bT]

/-- The pure integer core: parity table. -/
theorem int_core (k : Ix) (m n p r a₀ b₀ a₁ b₁ : ℤ) (hmn : (m - n) % 2 = 0) (hpr : (p - r) % 2 = 0)
    (h1 : a₀ % 2 = 0) (h2 : b₀ % 2 = 0) (h3 : a₁ % 2 = 1) (h4 : b₁ % 2 = 1)
    (D2 D3 D4 D5 : ℤ)
    (e2 : D2 = 2 * m + 2 * aT k + (eZ k 1 - 1) * (a₀ + a₁))
    (e3 : D3 = 2 * p + 2 * bT k + (eZ k 2 - 1) * (b₀ + b₁))
    (e4 : D4 = 2 * n + (eZ k 3 - 1) * a₀)
    (e5 : D5 = 2 * r + (eZ k 4 - 1) * b₀)
    (b2 : -4 < D2 ∧ D2 < 4 ∧ (eZ k 1 = 1 → D2 = 0))
    (b3 : -4 < D3 ∧ D3 < 4 ∧ (eZ k 2 = 1 → D3 = 0))
    (z4 : D4 = 0) (z5 : D5 = 0) : D2 = 0 ∧ D3 = 0 := by
  obtain ⟨b2a, b2b, b2c⟩ := b2
  obtain ⟨b3a, b3b, b3c⟩ := b3
  cases k <;> simp [eZ, aT, bT] at e2 e3 e4 e5 b2c b3c <;> omega

/-- Real bound for one coordinate. -/
theorem d_bound (L s X c c' e Dr B M : ℝ) (hL : 0 < L) (he : e = 1 ∨ e = -1) (hs : 0 ≤ s)
    (hX : |X| ≤ M) (hc : |c| ≤ B) (hc' : |c'| ≤ B)
    (hE : Dr * L = (X + s * c') - e * (X + s * c)) :
    |Dr| * L ≤ 2 * M + 2 * s * B ∧ (e = 1 → |Dr| * L ≤ 2 * s * B) := by
  have hDL : |Dr| * L = |Dr * L| := by rw [abs_mul, abs_of_pos hL]
  have hsc : |s * c| ≤ s * B := by rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hc hs
  have hsc' : |s * c'| ≤ s * B := by rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hc' hs
  rw [abs_le] at hsc hsc' hX
  rcases he with rfl | rfl
  · refine ⟨?_, fun _ => ?_⟩
    · rw [hDL, abs_le]; constructor <;> nlinarith [hsc.1, hsc.2, hsc'.1, hsc'.2, hX.1, hX.2]
    · rw [hDL, abs_le]; constructor <;> nlinarith [hsc.1, hsc.2, hsc'.1, hsc'.2]
  · refine ⟨?_, fun h => absurd h (by norm_num)⟩
    rw [hDL, abs_le]; constructor <;> nlinarith [hsc.1, hsc.2, hsc'.1, hsc'.2, hX.1, hX.2]

/-- Transport of the window relation to the frame of `o`. -/
theorem window_conj (P : Params) (fr : ArrFrame) (s : ℝ) (h : Equiv.Perm H) (γ : H) (k : Ix)
    (hdec : (Phi fr.F)⁻¹ * h * Phi fr.F = L γ * L (sv k) * ofAut (gA k)) (z z' : E7)
    (hrel : h (arrPt P fr s z) = arrPt P fr s z') :
    (L γ * L (sv k) * ofAut (gA k)) (hExpAt P fr.o (NearAux.Wv fr s z)) =
      hExpAt P fr.o (NearAux.Wv fr s z') := by
  rw [← hdec]
  have := hrel
  simp only [arrPt] at this
  show (Phi fr.F)⁻¹ (h (Phi fr.F (hExpAt P fr.o (fr.X + s • v16 z)))) = hExpAt P fr.o (fr.X + s • v16 z')
  rw [this]
  simp [NearAux.Wv]

theorem coord_le (i : Fin 7) (z : E7) {B : ℝ} (h : ‖z‖ ≤ B) : |E7.coord i z| ≤ B :=
  (arrC_abs_coord i z).trans h

/-- Algebraic assembly: base shifts vanish. -/
theorem basefix_alg (P : Params) (hP : P.L2 = P.L3) (fr : ArrFrame) {s Rm : ℝ} (hs : 0 < s) (hR : 2 ≤ Rm)
    (hfar : 8 * (Rm + 2) * s ≤ P.L2)
    (h1 : fr.a₀ % 2 = 0) (h2 : fr.b₀ % 2 = 0) (h3 : fr.a₁ % 2 = 1) (h4 : fr.b₁ % 2 = 1)
    (hX1 : |fr.X 1| ≤ P.L2) (hX2 : |fr.X 2| ≤ P.L2) (hX3 : |fr.X 3| ≤ s) (hX4 : |fr.X 4| ≤ s)
    (γ : H) (hγ : γ ∈ Gamma) (k : Ix) (z z' : E7) (hz : ‖z‖ ≤ Rm + 2) (hz' : ‖z'‖ ≤ Rm + 2)
    (hrel : (L γ * L (sv k) * ofAut (gA k)) (hExpAt P fr.o (NearAux.Wv fr s z)) =
      hExpAt P fr.o (NearAux.Wv fr s z')) :
    ((L γ * L (sv k) * ofAut (gA k)) fr.o).y2 = fr.o.y2 ∧
    ((L γ * L (sv k) * ofAut (gA k)) fr.o).y3 = fr.o.y3 ∧
    ((L γ * L (sv k) * ofAut (gA k)) fr.o).y4 = fr.o.y4 ∧
    ((L γ * L (sv k) * ofAut (gA k)) fr.o).y5 = fr.o.y5 := by
  obtain ⟨u, v, m, n, p, r, rfl, hu, hmn, hpr⟩ := hγ
  have hL2 := P.L2_pos
  have hL3 : 0 < P.L3 := P.L3_pos
  obtain ⟨o2, o3, o4, o5, -⟩ := arrC_o fr
  obtain ⟨-, t2, t3, t4, t5, t6⟩ := sv_tab k
  have gE := gA_tab k
  have E := fun (f : H → ℝ) => congrArg f hrel
  have E2 := E H.y2
  have E3 := E H.y3
  have E4 := E H.y4
  have E5 := E H.y5
  simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gE, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5,
    NearAux.hExpAt_y2, NearAux.hExpAt_y3, NearAux.hExpAt_y4, NearAux.hExpAt_y5, t2, t3, t4, t5,
    gam, NearAux.Wv_apply] at E2 E3 E4 E5
  simp only [Equiv.Perm.mul_apply, Nil.L_apply, ofAut_apply, gE, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5,
    t2, t3, t4, t5, gam, o2, o3, o4, o5]
  have hcoord : ∀ (i : Fin 7) (w : E7), ‖w‖ ≤ Rm + 2 → |E7.coord i w| ≤ Rm + 2 := fun i w hw => coord_le i w hw
  have hsB : s * (Rm + 2) ≤ P.L2 / 8 := by linarith
  have hRs := mul_nonneg (sub_nonneg.2 hR) hs.le
  have hs32 : s ≤ P.L2 / 32 := by linarith
  have hLL : P.L3 = P.L2 := hP.symm
  rw [hLL] at E3 E5
  rw [o2] at E2
  rw [o3] at E3
  rw [o4] at E4
  rw [o5] at E5
  have f1 : (Fin.succ (1 : Fin 6)) = (2 : Fin 7) := rfl
  have f2 : (Fin.succ (2 : Fin 6)) = (3 : Fin 7) := rfl
  have f3 : (Fin.succ (3 : Fin 6)) = (4 : Fin 7) := rfl
  have f4 : (Fin.succ (4 : Fin 6)) = (5 : Fin 7) := rfl
  rw [f1] at E2
  rw [f2] at E3
  rw [f3] at E4
  rw [f4] at E5
  -- the integer shifts
  set D2 : ℤ := 2 * m + 2 * aT k + (eZ k 1 - 1) * (fr.a₀ + fr.a₁) with hD2
  set D3 : ℤ := 2 * p + 2 * bT k + (eZ k 2 - 1) * (fr.b₀ + fr.b₁) with hD3
  set D4 : ℤ := 2 * n + (eZ k 3 - 1) * fr.a₀ with hD4
  set D5 : ℤ := 2 * r + (eZ k 4 - 1) * fr.b₀ with hD5
  have q2 : (D2 : ℝ) * P.L2 = (fr.X 1 + s * E7.coord 2 z') - eTab k 1 * (fr.X 1 + s * E7.coord 2 z) := by
    rw [hD2]; push_cast; rw [eTab_cast] at E2 ⊢
    field_simp at E2; linear_combination E2
  have q3 : (D3 : ℝ) * P.L2 = (fr.X 2 + s * E7.coord 3 z') - eTab k 2 * (fr.X 2 + s * E7.coord 3 z) := by
    rw [hD3]; push_cast; rw [eTab_cast] at E3 ⊢
    field_simp at E3; linear_combination E3
  have q4 : (D4 : ℝ) * P.L2 = (fr.X 3 + s * E7.coord 4 z') - eTab k 3 * (fr.X 3 + s * E7.coord 4 z) := by
    rw [hD4]; push_cast; rw [eTab_cast] at E4 ⊢
    field_simp at E4; linear_combination E4
  have q5 : (D5 : ℝ) * P.L2 = (fr.X 4 + s * E7.coord 5 z') - eTab k 4 * (fr.X 4 + s * E7.coord 5 z) := by
    rw [hD5]; push_cast; rw [eTab_cast] at E5 ⊢
    field_simp at E5; linear_combination E5
  have bd : ∀ (j : Fin 6) (X M : ℝ) (D : ℤ), |X| ≤ M →
      (D : ℝ) * P.L2 = (X + s * E7.coord j.succ z') - eTab k j * (X + s * E7.coord j.succ z) →
      |(D : ℝ)| * P.L2 ≤ 2 * M + 2 * s * (Rm + 2) ∧ (eTab k j = 1 → |(D : ℝ)| * P.L2 ≤ 2 * s * (Rm + 2)) :=
    fun j X M D hX hq => d_bound P.L2 s X _ _ _ _ (Rm + 2) M hL2 (eTab_pm k j) hs.le hX
      (hcoord _ z hz) (hcoord _ z' hz') hq
  obtain ⟨b2, b2'⟩ := bd 1 _ _ _ hX1 q2
  obtain ⟨b3, b3'⟩ := bd 2 _ _ _ hX2 q3
  obtain ⟨b4, -⟩ := bd 3 _ _ _ hX3 q4
  obtain ⟨b5, -⟩ := bd 4 _ _ _ hX4 q5
  have lt_of : ∀ (D : ℤ) (c : ℝ), |(D : ℝ)| * P.L2 ≤ c * P.L2 → |(D : ℝ)| ≤ c := fun D c h =>
    le_of_mul_le_mul_right h hL2
  have z0 : ∀ (D : ℤ), |(D : ℝ)| ≤ 1 / 2 → D = 0 := fun D h => by
    have : |D| < 1 := by
      have : |(D : ℝ)| < 1 := by linarith
      exact_mod_cast this
    exact Int.abs_lt_one_iff.mp this
  have z4 : D4 = 0 := z0 _ (lt_of _ _ (by linarith))
  have z5 : D5 = 0 := z0 _ (lt_of _ _ (by linarith))
  have c2 : -4 < D2 ∧ D2 < 4 ∧ (eZ k 1 = 1 → D2 = 0) := by
    have h := lt_of D2 (9 / 4) (by linarith)
    rw [abs_le] at h
    refine ⟨?_, ?_, fun he => ?_⟩
    · have : (-4 : ℝ) < D2 := by linarith [h.1]
      exact_mod_cast this
    · have : (D2 : ℝ) < 4 := by linarith [h.2]
      exact_mod_cast this
    · refine z0 _ (lt_of _ _ ?_)
      have := b2' (by rw [eTab_cast]; exact_mod_cast he)
      linarith
  have c3 : -4 < D3 ∧ D3 < 4 ∧ (eZ k 2 = 1 → D3 = 0) := by
    have h := lt_of D3 (9 / 4) (by linarith)
    rw [abs_le] at h
    refine ⟨?_, ?_, fun he => ?_⟩
    · have : (-4 : ℝ) < D3 := by linarith [h.1]
      exact_mod_cast this
    · have : (D3 : ℝ) < 4 := by linarith [h.2]
      exact_mod_cast this
    · refine z0 _ (lt_of _ _ ?_)
      have := b3' (by rw [eTab_cast]; exact_mod_cast he)
      linarith
  obtain ⟨y2, y3⟩ := int_core k m n p r fr.a₀ fr.b₀ fr.a₁ fr.b₁ hmn hpr h1 h2 h3 h4 D2 D3 D4 D5 hD2 hD3 hD4 hD5 c2 c3 z4 z5
  have r2 : (D2 : ℝ) = 0 := by exact_mod_cast y2
  have r3 : (D3 : ℝ) = 0 := by exact_mod_cast y3
  have r4 : (D4 : ℝ) = 0 := by exact_mod_cast z4
  have r5 : (D5 : ℝ) = 0 := by exact_mod_cast z5
  rw [hD2] at r2; rw [hD3] at r3; rw [hD4] at r4; rw [hD5] at r5
  push_cast at r2 r3 r4 r5
  rw [eTab_cast, eTab_cast, eTab_cast, eTab_cast]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {Is : ℕ → ConstructionInput}

/-- Frame bound: `|X₃|, |X₄| ≤ s` (the point `y₀` lies at distance `s` from the own plane). -/
theorem frame_X34 (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) (Rm : ℝ) (hA : ArrHyp hI Sf k p₀ fr Rm) :
    |fr.X 3| ≤ hiS hI Sf k p₀ ∧ |fr.X 4| ≤ hiS hI Sf k p₀ := by
  have hA' := hA
  obtain ⟨hfr, hR2, hRX, hmar, hfar⟩ := hA
  set P := (Is (k + Sf.N₀)).P with hPdef
  obtain ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hy0, hX1, hX2, q, hqF, hqa, hqb, hqc, hqr⟩ := hfr
  have hy := arrGB_arrPt_zero (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀)
    ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hy0, hX1, hX2, q, hqF, hqa, hqb, hqc, hqr⟩
  have hsr := arrGB_s_eq_rmin hI Sf k p₀ fr Rm hA'
  have hq0 : rPlane P.L2 P.L3 P.LT q (arrPt P fr (hiS hI Sf k p₀) 0) = hiS hI Sf k p₀ := by
    rw [hy, hqr, hsr]
  obtain ⟨o1, o2, o3⟩ := arrC_own P fr (hiS hI Sf k p₀) 0 q hqF hqa hqb
  have hW0 : ∀ i : Fin 6, arrW fr (hiS hI Sf k p₀) 0 i = fr.X i := fun i => by rw [arrC_W_coord]; simp
  simp only [hW0] at o1 o2
  refine ⟨?_, ?_⟩
  · have := arrC_rPlane_ge_fst P q (arrPt P fr (hiS hI Sf k p₀) 0); rw [o1, hq0] at this; exact this
  · have := arrC_rPlane_ge_snd P q (arrPt P fr (hiS hI Sf k p₀) 0); rw [o2, hq0] at this; exact this

/-- **D2b.** -/
theorem tra_window_basefix' (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ)
    (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ) (hA : ArrHyp hI Sf k p₀ fr Rm)
    (h : Pihat) (z z' : E7) (hz : ‖z‖ ≤ Rm + 2) (hz' : ‖z'‖ ≤ Rm + 2)
    (hrel : (h.1 : Equiv.Perm H) (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) z) =
      arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) z') :
    (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y2 = fr.o.y2 ∧
    (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y3 = fr.o.y3 ∧
    (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y4 = fr.o.y4 ∧
    (((Phi fr.F)⁻¹ * h.1 * Phi fr.F) fr.o).y5 = fr.o.y5 := by
  obtain ⟨hX3, hX4⟩ := frame_X34 hI Sf k p₀ fr Rm hA
  obtain ⟨hfr, hR2, hRX, hmar, hfar⟩ := hA
  set P := (Is (k + Sf.N₀)).P with hPdef
  have hP : P.L2 = P.L3 := hI.L2_eq_L3 _
  have hLb : Scales.Lb P = P.L2 := hsa_Lb_eq hI _
  have hfar' : 8 * (Rm + 2) * hiS hI Sf k p₀ ≤ P.L2 := by rw [← hLb]; exact hfar
  have hs : 0 < hiS hI Sf k p₀ := whn_s_pos hI Sf k p₀
  obtain ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hy0, hX1, hX2, q, hqF, hqa, hqb, hqc, hqr⟩ := hfr
  have hh' := NearAux.phi_conj_mem fr.F h.2
  obtain ⟨γ, hγ, k', hdec⟩ := (lem_groups_c_decomposition.1 _ hh')
  rw [hdec]
  exact basefix_alg P hP fr hs hR2 hfar' (Int.even_iff.1 hpar1) (Int.even_iff.1 hpar2) (Int.odd_iff.1 hpar3)
    (Int.odd_iff.1 hpar4) hX1 (hP ▸ hX2) hX3 hX4 γ hγ k' z z' hz hz'
    (window_conj P fr _ h.1 γ k' hdec z z' hrel)

end TraD2b
end Approx
end EinsteinSmallDiameter
