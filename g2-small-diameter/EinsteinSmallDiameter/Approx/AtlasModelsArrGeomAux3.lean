import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearModels
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux1
import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFieldsAux1

/-!
# Array geometry helpers, part 3: radius of the array points (`arrG_rmin`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil Models

/-- The exponential-coordinate vector of the array point at `w`. -/
noncomputable def arrW (fr : ArrFrame) (s : ℝ) (w : E7) : E6 := fr.X + s • v16 w

/-- The point `Φ_F⁻¹ (arrPt w)`. -/
noncomputable def arrZ (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) : H :=
  toE6.symm (abxCFt P (arrW fr s w) (toE6 fr.o) 1)

theorem arrC_phiinv (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) :
    (Nil.Phi fr.F)⁻¹ (arrPt P fr s w) = arrZ P fr s w := by
  unfold arrPt arrZ arrW hExpAt
  simp

theorem arrC_o (fr : ArrFrame) : fr.o.y2 = fr.a₀ + fr.a₁ ∧ fr.o.y3 = fr.b₀ + fr.b₁ ∧ fr.o.y4 = fr.a₀ ∧
    fr.o.y5 = fr.b₀ ∧ fr.o.y6 = fr.c₀ := by
  simp [ArrFrame.o, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6]

theorem arrC_z2 (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) :
    (arrZ P fr s w).y2 = fr.a₀ + fr.a₁ + arrW fr s w 1 / P.L2 := by
  show (abxCFt P (arrW fr s w) (toE6 fr.o) 1) 1 = _
  simp [abxCFt, (arrC_o fr).1]
theorem arrC_z3 (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) :
    (arrZ P fr s w).y3 = fr.b₀ + fr.b₁ + arrW fr s w 2 / P.L3 := by
  show (abxCFt P (arrW fr s w) (toE6 fr.o) 1) 2 = _
  simp [abxCFt, (arrC_o fr).2.1]
theorem arrC_z4 (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) :
    (arrZ P fr s w).y4 = fr.a₀ + arrW fr s w 3 / P.L2 := by
  show (abxCFt P (arrW fr s w) (toE6 fr.o) 1) 3 = _
  simp [abxCFt, (arrC_o fr).2.2.1]
theorem arrC_z5 (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) :
    (arrZ P fr s w).y5 = fr.b₀ + arrW fr s w 4 / P.L3 := by
  show (abxCFt P (arrW fr s w) (toE6 fr.o) 1) 4 = _
  simp [abxCFt, (arrC_o fr).2.2.2.1]
theorem arrC_z6 (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) :
    (arrZ P fr s w).y6 = fr.c₀ + arrW fr s w 5 / P.LT + (arrW fr s w 3 / P.L2) * (fr.b₀ + fr.b₁ + arrW fr s w 2 / (2 * P.L3)) +
      (arrW fr s w 4 / P.L3) * (fr.a₀ + fr.a₁ + arrW fr s w 1 / (2 * P.L2)) := by
  show (abxCFt P (arrW fr s w) (toE6 fr.o) 1) 5 = _
  simp [abxCFt, (arrC_o fr).1, (arrC_o fr).2.1, (arrC_o fr).2.2.2.2]

/-- **Transverse coordinates of an own-array plane** (same family, labels `(a₀, b₀, c)`) at the array point `arrPt w`:
`(W₃, W₄, W₅ + L_T(c₀ − c) − L_T/(2L₂L₃)(W₁W₄ + W₂W₃))`, `W = X + s w_H`. -/
theorem arrC_own (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) (q : PlaneIdx) (hF : q.F = fr.F)
    (ha : q.a = fr.a₀) (hb : q.b = fr.b₀) :
    (Xpl P.L2 P.L3 P.LT q (arrPt P fr s w)).1 = arrW fr s w 3 ∧
    (Xpl P.L2 P.L3 P.LT q (arrPt P fr s w)).2.1 = arrW fr s w 4 ∧
    (Xpl P.L2 P.L3 P.LT q (arrPt P fr s w)).2.2 = arrW fr s w 5 + P.LT * (fr.c₀ - q.c) -
      P.LT / (2 * P.L2 * P.L3) * (arrW fr s w 1 * arrW fr s w 4 + arrW fr s w 2 * arrW fr s w 3) := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  have e : (Nil.Phi q.F)⁻¹ (arrPt P fr s w) = arrZ P fr s w := by rw [hF]; exact arrC_phiinv P fr s w
  refine ⟨?_, ?_, ?_⟩
  · rw [Xpl_fst, e, arrC_z4, ha]; field_simp; ring
  · rw [Xpl_snd, e, arrC_z5, hb]; field_simp; ring
  · rw [Xpl_thd, e, arrC_z6, arrC_z5, arrC_z4, arrC_z3, arrC_z2, ha, hb]; field_simp; ring

theorem arrC_arrPt (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) :
    arrPt P fr s w = Nil.Phi fr.F (arrZ P fr s w) := by
  unfold arrPt arrZ arrW hExpAt; rfl

/-- The partner family of `F`: `σ ↔ σθ₃`, `σθ₁ ↔ σθ₂`. -/
def parFam : Fam → Fam
  | Fam.F0 => Fam.F3
  | Fam.F3 => Fam.F0
  | Fam.F1 => Fam.F2
  | Fam.F2 => Fam.F1

/-- Labels `(ā, b̄, c̄₀)` of the partner planes (`c̄ = c̄₀ + m`, `m = 2j + 1`). -/
def parLab (F : Fam) (a0 b0 c0 a1 b1 : ℤ) : ℤ × ℤ × ℤ :=
  match F with
  | Fam.F0 => (a0 + a1 - 1, b0 + b1 - 1, -3 + a0 + b0 + c0 + a1 + b1 - 2 * (a0 * b0) - a0 * b1 - b0 * a1)
  | Fam.F3 => (1 - a0 - a1, 1 - b0 - b1, 3 - a0 - b0 + c0 - a1 - b1 - 2 * (a0 * b0) - a0 * b1 - b0 * a1)
  | Fam.F1 => (-1 - a0 - a1, 1 - b0 - b1, -1 + a0 + b0 + c0 + a1 + b1 - 2 * (a0 * b0) - a0 * b1 - b0 * a1)
  | Fam.F2 => (1 + a0 + a1, 1 + b0 + b1, 1 + a0 - b0 + c0 + a1 - b1 - 2 * (a0 * b0) - a0 * b1 - b0 * a1)

/-- **Transverse coordinates of a partner-array plane** at `arrPt w`: `(±W₁, ±W₂, W₅ − m L_T + L_T/(2L₂L₃)(W₁W₄ + W₂W₃))`
with `m = c − c̄₀`. -/
theorem arrC_par (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) (q : PlaneIdx) (hF : q.F = parFam fr.F)
    (ha : q.a = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).1) (hb : q.b = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.1) :
    ∃ σ1 σ2 : ℝ, (σ1 = 1 ∨ σ1 = -1) ∧ (σ2 = 1 ∨ σ2 = -1) ∧
    (Xpl P.L2 P.L3 P.LT q (arrPt P fr s w)).1 = σ1 * arrW fr s w 1 ∧
    (Xpl P.L2 P.L3 P.LT q (arrPt P fr s w)).2.1 = σ2 * arrW fr s w 2 ∧
    (Xpl P.L2 P.L3 P.LT q (arrPt P fr s w)).2.2 = arrW fr s w 5 -
      P.LT * (q.c - (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.2 : ℤ) +
      P.LT / (2 * P.L2 * P.L3) * (arrW fr s w 1 * arrW fr s w 4 + arrW fr s w 2 * arrW fr s w 3) := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  have z2 := arrC_z2 P fr s w
  have z3 := arrC_z3 P fr s w
  have z4 := arrC_z4 P fr s w
  have z5 := arrC_z5 P fr s w
  have z6 := arrC_z6 P fr s w
  rw [arrC_arrPt]
  generalize arrZ P fr s w = z at z2 z3 z4 z5 z6
  generalize arrW fr s w = W at z2 z3 z4 z5 z6 ⊢
  unfold parFam at hF
  unfold parLab at ha hb
  rcases hFr : fr.F with _ | _ | _ | _ <;> rw [hFr] at hF ha hb <;> simp only at hF ha hb
  all_goals have ha' : (q.a : ℝ) = _ := congrArg (fun t : ℤ => (t : ℝ)) ha
  all_goals have hb' : (q.b : ℝ) = _ := congrArg (fun t : ℤ => (t : ℝ)) hb
  all_goals push_cast at ha' hb'
  · -- σ, partner σθ₃
    have e : (Nil.Phi Fam.F0) z = z := rfl
    refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · rw [Xpl_fst, hF, Phi_inv_F3, e, ha']; simp only [Phi3inv]; rw [z2]; push_cast; field_simp; ring
    · rw [Xpl_snd, hF, Phi_inv_F3, e, hb']; simp only [Phi3inv]; rw [z3]; push_cast; field_simp; ring
    · rw [Xpl_thd, hF, Phi_inv_F3, e]; simp only [Phi3inv]
      rw [z2, z3, z4, z5, z6, ha', hb']; simp only [parLab]; push_cast; field_simp; ring
  · have e : (Nil.Phi Fam.F3) z = Phi3 z := rfl
    refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_, ?_, ?_⟩
    · rw [Xpl_fst, hF, Phi_inv_F0, e, ha']; simp only [Phi3_apply]; rw [z2]; push_cast; field_simp; ring
    · rw [Xpl_snd, hF, Phi_inv_F0, e, hb']; simp only [Phi3_apply]; rw [z3]; push_cast; field_simp; ring
    · rw [Xpl_thd, hF, Phi_inv_F0, e]; simp only [Phi3_apply]
      rw [z2, z3, z4, z5, z6, ha', hb']; simp only [parLab]; push_cast; field_simp; ring
  · have e : (Nil.Phi Fam.F1) z = Phi1 z := rfl
    refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_, ?_, ?_⟩
    · rw [Xpl_fst, hF, Phi_inv_F2, e, ha']; simp only [Phi2inv, Phi1_apply]; rw [z2]; push_cast; field_simp; ring
    · rw [Xpl_snd, hF, Phi_inv_F2, e, hb']; simp only [Phi2inv, Phi1_apply]; rw [z3]; push_cast; field_simp; ring
    · rw [Xpl_thd, hF, Phi_inv_F2, e]; simp only [Phi2inv, Phi1_apply]
      rw [z2, z3, z4, z5, z6, ha', hb']; simp only [parLab]; push_cast; field_simp; ring
  · have e : (Nil.Phi Fam.F2) z = Phi2 z := rfl
    refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · rw [Xpl_fst, hF, Phi_inv_F1, e, ha']; simp only [Phi1inv, Phi2_apply]; rw [z2]; push_cast; field_simp; ring
    · rw [Xpl_snd, hF, Phi_inv_F1, e, hb']; simp only [Phi1inv, Phi2_apply]; rw [z3]; push_cast; field_simp; ring
    · rw [Xpl_thd, hF, Phi_inv_F1, e]; simp only [Phi1inv, Phi2_apply]
      rw [z2, z3, z4, z5, z6, ha', hb']; simp only [parLab]; push_cast; field_simp; ring

theorem arrC_parLab_even (F : Fam) (a0 b0 c0 a1 b1 : ℤ) (h1 : a0 % 2 = 0) (h2 : b0 % 2 = 0) (h3 : a1 % 2 = 1)
    (h4 : b1 % 2 = 1) (h5 : c0 % 2 = 0) (j : ℤ) :
    (parLab F a0 b0 c0 a1 b1).1 % 2 = 0 ∧ (parLab F a0 b0 c0 a1 b1).2.1 % 2 = 0 ∧
      ((parLab F a0 b0 c0 a1 b1).2.2 + (2 * j + 1)) % 2 = 0 := by
  have hp1 : (a0 * b0) % 2 = 0 := by rw [Int.mul_emod, h1]; simp
  have hp2 : (a0 * b1) % 2 = 0 := by rw [Int.mul_emod, h1]; simp
  have hp3 : (b0 * a1) % 2 = 0 := by rw [Int.mul_emod, h2]; simp
  cases F <;> simp only [parLab] <;> generalize a0 * b0 = p1 at * <;> generalize a0 * b1 = p2 at * <;>
    generalize b0 * a1 = p3 at * <;> omega

/-- The own-array plane `j` as a `PlaneIdx`. -/
def ownPl (fr : ArrFrame) (h1 : fr.a₀ % 2 = 0) (h2 : fr.b₀ % 2 = 0) (h5 : fr.c₀ % 2 = 0) (j : ℤ) : PlaneIdx :=
  ⟨fr.F, fr.a₀, fr.b₀, fr.c₀ + 2 * j, ⟨h1, h2, by omega⟩⟩

/-- The partner-array plane `j` as a `PlaneIdx`. -/
def parPl (fr : ArrFrame) (h1 : fr.a₀ % 2 = 0) (h2 : fr.b₀ % 2 = 0) (h3 : fr.a₁ % 2 = 1) (h4 : fr.b₁ % 2 = 1)
    (h5 : fr.c₀ % 2 = 0) (j : ℤ) : PlaneIdx :=
  ⟨parFam fr.F, (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).1, (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.1,
    (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.2 + (2 * j + 1), by
      have := arrC_parLab_even fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁ h1 h2 h3 h4 h5 j
      generalize fr.F = F at this ⊢
      cases F <;> simp only [parFam, Fam.par] <;> exact this⟩

theorem near_gen (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x : ℝ) (zc m a : ℤ) (r : ℝ) (hx : |x - zc| ≤ r)
    (h : |(σ : ℝ) * x + m - a| < 13 / 16) :
    (r ≤ 3 / 16 → σ * zc + m - a = 0) ∧ (r ≤ 37 / 32 → -1 ≤ σ * zc + m - a ∧ σ * zc + m - a ≤ 1) := by
  have hN : |((σ * zc + m - a : ℤ) : ℝ)| < 13 / 16 + r := by
    have e : ((σ * zc + m - a : ℤ) : ℝ) = ((σ : ℝ) * x + m - a) - σ * (x - zc) := by push_cast; ring
    have hs : |(σ : ℝ) * (x - zc)| ≤ r := by
      rcases hσ with rfl | rfl <;> simp [abs_sub_comm] <;> simpa [abs_sub_comm] using hx
    rw [e]
    calc |((σ : ℝ) * x + m - a) - σ * (x - zc)| ≤ |(σ : ℝ) * x + m - a| + |(σ : ℝ) * (x - zc)| := abs_sub _ _
      _ < 13 / 16 + r := by linarith
  constructor
  · intro hr
    have h1 : |((σ * zc + m - a : ℤ) : ℝ)| < 1 := by linarith
    have h2 : |σ * zc + m - a| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega
  · intro hr
    have h1 : |((σ * zc + m - a : ℤ) : ℝ)| < 2 := by linarith
    have h2 : |σ * zc + m - a| < 2 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega

/-- **Far planes.** For `z = Φ_F⁻¹ y` near the frame point, a plane whose two base coordinates are both within `13/16` is
an own- or partner-array plane (labels). -/
theorem arrC_far_aux (F F' : Fam) (z : H) (a b a0 b0 a1 b1 c0 : ℤ) (h1 : a0 % 2 = 0) (h2 : b0 % 2 = 0)
    (h3 : a1 % 2 = 1) (h4' : b1 % 2 = 1) (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hz2 : |z.y2 - ((a0 + a1 : ℤ) : ℝ)| ≤ 37 / 32) (hz3 : |z.y3 - ((b0 + b1 : ℤ) : ℝ)| ≤ 37 / 32)
    (hz4 : |z.y4 - (a0 : ℝ)| ≤ 3 / 16) (hz5 : |z.y5 - (b0 : ℝ)| ≤ 3 / 16)
    (h4 : |((Nil.Phi F')⁻¹ ((Nil.Phi F) z)).y4 - a| < 13 / 16)
    (h5 : |((Nil.Phi F')⁻¹ ((Nil.Phi F) z)).y5 - b| < 13 / 16) :
    (F' = F ∧ a = a0 ∧ b = b0) ∨
      (F' = parFam F ∧ a = (parLab F a0 b0 c0 a1 b1).1 ∧ b = (parLab F a0 b0 c0 a1 b1).2.1) := by
  cases F <;> cases F'
  · -- F = F0, F' = F0
    have eF : (Nil.Phi Fam.F0) z = z := rfl
    have Y4 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F0) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F0) z)).y5 = ((1:ℤ):ℝ) * z.y5 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (0:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y5 b0 (0:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.1 (by norm_num)
    left; exact ⟨rfl, by omega, by omega⟩
  · -- F = F0, F' = F3
    have eF : (Nil.Phi Fam.F0) z = z := rfl
    have Y4 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F0) z)).y4 = ((1:ℤ):ℝ) * z.y2 + ((-1:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F0) z)).y5 = ((1:ℤ):ℝ) * z.y3 + ((-1:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y2 (a0 + a1) (-1:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y3 (b0 + b1) (-1:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.2 (by norm_num)
    right; refine ⟨rfl, ?_, ?_⟩ <;> simp only [parLab] <;> omega
  · -- F = F0, F' = F1
    have eF : (Nil.Phi Fam.F0) z = z := rfl
    have Y4 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F0) z)).y4 = ((1:ℤ):ℝ) * z.y2 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F0) z)).y5 = ((-1:ℤ):ℝ) * z.y5 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y2 (a0 + a1) (0:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (-1:ℤ) (by norm_num) z.y5 b0 (1:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.1 (by norm_num)
    exfalso; omega
  · -- F = F0, F' = F2
    have eF : (Nil.Phi Fam.F0) z = z := rfl
    have Y4 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F0) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((-1:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F0) z)).y5 = ((1:ℤ):ℝ) * z.y3 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (-1:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y3 (b0 + b1) (0:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.2 (by norm_num)
    exfalso; omega
  · -- F = F3, F' = F0
    have eF : (Nil.Phi Fam.F3) z = Phi3 z := rfl
    have Y4 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F3) z)).y4 = ((-1:ℤ):ℝ) * z.y2 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; simp only [Phi3_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F3) z)).y5 = ((-1:ℤ):ℝ) * z.y3 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; simp only [Phi3_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (-1:ℤ) (by norm_num) z.y2 (a0 + a1) (1:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (-1:ℤ) (by norm_num) z.y3 (b0 + b1) (1:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.2 (by norm_num)
    right; refine ⟨rfl, ?_, ?_⟩ <;> simp only [parLab] <;> omega
  · -- F = F3, F' = F3
    have eF : (Nil.Phi Fam.F3) z = Phi3 z := rfl
    have Y4 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F3) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv, Phi3_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F3) z)).y5 = ((1:ℤ):ℝ) * z.y5 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv, Phi3_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (0:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y5 b0 (0:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.1 (by norm_num)
    left; exact ⟨rfl, by omega, by omega⟩
  · -- F = F3, F' = F1
    have eF : (Nil.Phi Fam.F3) z = Phi3 z := rfl
    have Y4 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F3) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv, Phi3_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F3) z)).y5 = ((1:ℤ):ℝ) * z.y3 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv, Phi3_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (1:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y3 (b0 + b1) (0:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.2 (by norm_num)
    exfalso; omega
  · -- F = F3, F' = F2
    have eF : (Nil.Phi Fam.F3) z = Phi3 z := rfl
    have Y4 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F3) z)).y4 = ((-1:ℤ):ℝ) * z.y2 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv, Phi3_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F3) z)).y5 = ((1:ℤ):ℝ) * z.y5 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv, Phi3_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (-1:ℤ) (by norm_num) z.y2 (a0 + a1) (0:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y5 b0 (1:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.1 (by norm_num)
    exfalso; omega
  · -- F = F1, F' = F0
    have eF : (Nil.Phi Fam.F1) z = Phi1 z := rfl
    have Y4 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F1) z)).y4 = ((-1:ℤ):ℝ) * z.y2 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; simp only [Phi1_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F1) z)).y5 = ((-1:ℤ):ℝ) * z.y5 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; simp only [Phi1_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (-1:ℤ) (by norm_num) z.y2 (a0 + a1) (0:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (-1:ℤ) (by norm_num) z.y5 b0 (1:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.1 (by norm_num)
    exfalso; omega
  · -- F = F1, F' = F3
    have eF : (Nil.Phi Fam.F1) z = Phi1 z := rfl
    have Y4 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F1) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((-1:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv, Phi1_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F1) z)).y5 = ((-1:ℤ):ℝ) * z.y3 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv, Phi1_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (-1:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (-1:ℤ) (by norm_num) z.y3 (b0 + b1) (0:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.2 (by norm_num)
    exfalso; omega
  · -- F = F1, F' = F1
    have eF : (Nil.Phi Fam.F1) z = Phi1 z := rfl
    have Y4 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F1) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv, Phi1_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F1) z)).y5 = ((1:ℤ):ℝ) * z.y5 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv, Phi1_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (0:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y5 b0 (0:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.1 (by norm_num)
    left; exact ⟨rfl, by omega, by omega⟩
  · -- F = F1, F' = F2
    have eF : (Nil.Phi Fam.F1) z = Phi1 z := rfl
    have Y4 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F1) z)).y4 = ((-1:ℤ):ℝ) * z.y2 + ((-1:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv, Phi1_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F1) z)).y5 = ((-1:ℤ):ℝ) * z.y3 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv, Phi1_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (-1:ℤ) (by norm_num) z.y2 (a0 + a1) (-1:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (-1:ℤ) (by norm_num) z.y3 (b0 + b1) (1:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.2 (by norm_num)
    right; refine ⟨rfl, ?_, ?_⟩ <;> simp only [parLab] <;> omega
  · -- F = F2, F' = F0
    have eF : (Nil.Phi Fam.F2) z = Phi2 z := rfl
    have Y4 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F2) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; simp only [Phi2_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F0)⁻¹ ((Nil.Phi Fam.F2) z)).y5 = ((-1:ℤ):ℝ) * z.y3 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F0, eF]; simp only [Phi2_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (1:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (-1:ℤ) (by norm_num) z.y3 (b0 + b1) (0:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.2 (by norm_num)
    exfalso; omega
  · -- F = F2, F' = F3
    have eF : (Nil.Phi Fam.F2) z = Phi2 z := rfl
    have Y4 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F2) z)).y4 = ((1:ℤ):ℝ) * z.y2 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv, Phi2_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F3)⁻¹ ((Nil.Phi Fam.F2) z)).y5 = ((1:ℤ):ℝ) * z.y5 + ((-1:ℤ):ℝ) := by
      rw [Phi_inv_F3, eF]; simp only [Phi3inv, Phi2_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y2 (a0 + a1) (0:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y5 b0 (-1:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.1 (by norm_num)
    exfalso; omega
  · -- F = F2, F' = F1
    have eF : (Nil.Phi Fam.F2) z = Phi2 z := rfl
    have Y4 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F2) z)).y4 = ((1:ℤ):ℝ) * z.y2 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv, Phi2_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F1)⁻¹ ((Nil.Phi Fam.F2) z)).y5 = ((1:ℤ):ℝ) * z.y3 + ((1:ℤ):ℝ) := by
      rw [Phi_inv_F1, eF]; simp only [Phi1inv, Phi2_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y2 (a0 + a1) (1:ℤ) a (37 / 32 : ℝ) hz2 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y3 (b0 + b1) (1:ℤ) b (37 / 32 : ℝ) hz3 (by exact_mod_cast h5)
    have f4 := n4.2 (by norm_num)
    have f5 := n5.2 (by norm_num)
    right; refine ⟨rfl, ?_, ?_⟩ <;> simp only [parLab] <;> omega
  · -- F = F2, F' = F2
    have eF : (Nil.Phi Fam.F2) z = Phi2 z := rfl
    have Y4 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F2) z)).y4 = ((1:ℤ):ℝ) * z.y4 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv, Phi2_apply]; push_cast; ring
    have Y5 : ((Nil.Phi Fam.F2)⁻¹ ((Nil.Phi Fam.F2) z)).y5 = ((1:ℤ):ℝ) * z.y5 + ((0:ℤ):ℝ) := by
      rw [Phi_inv_F2, eF]; simp only [Phi2inv, Phi2_apply]; push_cast; ring
    rw [Y4] at h4; rw [Y5] at h5
    have n4 := near_gen (1:ℤ) (by norm_num) z.y4 a0 (0:ℤ) a (3 / 16 : ℝ) hz4 (by exact_mod_cast h4)
    have n5 := near_gen (1:ℤ) (by norm_num) z.y5 b0 (0:ℤ) b (3 / 16 : ℝ) hz5 (by exact_mod_cast h5)
    have f4 := n4.1 (by norm_num)
    have f5 := n5.1 (by norm_num)
    left; exact ⟨rfl, by omega, by omega⟩

/-- `rPlane ≥ |first transverse coordinate|`. -/
theorem arrC_rPlane_ge_fst (P : Params) (q : PlaneIdx) (y : H) : |(Xpl P.L2 P.L3 P.LT q y).1| ≤ rPlane P.L2 P.L3 P.LT q y := by
  unfold rPlane
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (Xpl P.L2 P.L3 P.LT q y).2.1, sq_nonneg (Xpl P.L2 P.L3 P.LT q y).2.2])

theorem arrC_rPlane_ge_snd (P : Params) (q : PlaneIdx) (y : H) : |(Xpl P.L2 P.L3 P.LT q y).2.1| ≤ rPlane P.L2 P.L3 P.LT q y := by
  unfold rPlane
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (Xpl P.L2 P.L3 P.LT q y).1, sq_nonneg (Xpl P.L2 P.L3 P.LT q y).2.2])

/-- **All other planes are far** (`≥ 13/16 L₂`): a plane that is not an own- or partner-array plane. -/
theorem arrC_far (P : Params) (hP : P.L2 = P.L3) (fr : ArrFrame) (s : ℝ) (w : E7)
    (h1 : fr.a₀ % 2 = 0) (h2 : fr.b₀ % 2 = 0) (h3 : fr.a₁ % 2 = 1) (h4 : fr.b₁ % 2 = 1)
    (hW1 : |arrW fr s w 1| ≤ 37 / 32 * P.L2) (hW2 : |arrW fr s w 2| ≤ 37 / 32 * P.L2)
    (hW3 : |arrW fr s w 3| ≤ 3 / 16 * P.L2) (hW4 : |arrW fr s w 4| ≤ 3 / 16 * P.L2) (q : PlaneIdx) :
    13 / 16 * P.L2 ≤ rPlane P.L2 P.L3 P.LT q (arrPt P fr s w) ∨
      (q.F = fr.F ∧ q.a = fr.a₀ ∧ q.b = fr.b₀) ∨
      (q.F = parFam fr.F ∧ q.a = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).1 ∧
        q.b = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.1) := by
  have hL := P.L2_pos
  by_cases hfar : 13 / 16 * P.L2 ≤ rPlane P.L2 P.L3 P.LT q (arrPt P fr s w)
  · exact Or.inl hfar
  right
  push_neg at hfar
  have hf1 := arrC_rPlane_ge_fst P q (arrPt P fr s w)
  have hf2 := arrC_rPlane_ge_snd P q (arrPt P fr s w)
  rw [Xpl_fst] at hf1
  rw [Xpl_snd] at hf2
  simp only [arrC_arrPt] at hfar hf1 hf2
  have e4 : |((Nil.Phi q.F)⁻¹ ((Nil.Phi fr.F) (arrZ P fr s w))).y4 - q.a| < 13 / 16 := by
    have : |P.L2 * (((Nil.Phi q.F)⁻¹ ((Nil.Phi fr.F) (arrZ P fr s w))).y4 - q.a)| < 13 / 16 * P.L2 := by
      rw [mul_sub]; linarith
    rw [abs_mul, abs_of_pos hL] at this
    nlinarith
  have e5 : |((Nil.Phi q.F)⁻¹ ((Nil.Phi fr.F) (arrZ P fr s w))).y5 - q.b| < 13 / 16 := by
    have : |P.L3 * (((Nil.Phi q.F)⁻¹ ((Nil.Phi fr.F) (arrZ P fr s w))).y5 - q.b)| < 13 / 16 * P.L2 := by
      rw [mul_sub]; linarith
    rw [abs_mul, abs_of_pos (hP ▸ hL)] at this
    rw [← hP] at this
    nlinarith
  have z2 := arrC_z2 P fr s w
  have z3 := arrC_z3 P fr s w
  have z4 := arrC_z4 P fr s w
  have z5 := arrC_z5 P fr s w
  have hd : ∀ x : ℝ, |x| ≤ 37 / 32 * P.L2 → |x / P.L2| ≤ 37 / 32 := fun x hx => by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith
  have hd' : ∀ x : ℝ, |x| ≤ 3 / 16 * P.L2 → |x / P.L2| ≤ 3 / 16 := fun x hx => by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith
  have hq2 := q.par
  have hq2' : q.a % 2 = 0 ∧ q.b % 2 = 0 := ⟨hq2.1, hq2.2.1⟩
  refine arrC_far_aux fr.F q.F (arrZ P fr s w) q.a q.b fr.a₀ fr.b₀ fr.a₁ fr.b₁ fr.c₀ h1 h2 h3 h4 hq2'.1 hq2'.2 ?_ ?_ ?_ ?_ e4 e5
  · rw [z2]; push_cast; simpa using hd _ hW1
  · rw [z3, ← hP]; push_cast; simpa using hd _ (hP ▸ hW2)
  · rw [z4]; simpa using hd' _ hW3
  · rw [z5, ← hP]; simpa using hd' _ (hP ▸ hW4)

/-- **Distance to a coordinate 3-plane**: `infDist w {pⁱ = a, pʲ = b, pᵏ = c} = √((wⁱ−a)² + (wʲ−b)² + (wᵏ−c)²)`. -/
theorem arrC_infDist3 (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) (w : E7) :
    infDist w (cylPlane3 i j k a b c : Set E7) =
      Real.sqrt ((E7.coord i w - a) ^ 2 + (E7.coord j w - b) ^ 2 + (E7.coord k w - c) ^ 2) := by
  have hne := NearAux.cylPlane3_nonempty i j k hij hik hjk a b c
  apply le_antisymm
  · set x : E7 := w + (a - E7.coord i w) • E7.e i + (b - E7.coord j w) • E7.e j + (c - E7.coord k w) • E7.e k with hx
    have hmem : x ∈ (cylPlane3 i j k a b c : Set E7) := by
      show x ∈ cylPlane3 i j k a b c
      rw [NearAux.mem_cylPlane3]
      simp [hx, E7.coord_e, hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    have hv : x - w = (a - E7.coord i w) • E7.e i + (b - E7.coord j w) • E7.e j + (c - E7.coord k w) • E7.e k := by
      simp only [hx]; abel
    have hsum : ‖x - w‖ ^ 2 = (E7.coord i w - a) ^ 2 + (E7.coord j w - b) ^ 2 + (E7.coord k w - c) ^ 2 := by
      rw [E7.norm_sq_eq]
      have hc : ∀ l : Fin 7, E7.coord l (x - w) * E7.coord l (x - w) =
          (if l = i then (E7.coord i w - a) ^ 2 else 0) + (if l = j then (E7.coord j w - b) ^ 2 else 0) +
            (if l = k then (E7.coord k w - c) ^ 2 else 0) := by
        intro l
        by_cases h1 : l = i
        · subst h1; simp [hv, E7.coord_e, hij, hik]; ring
        by_cases h2 : l = j
        · subst h2; simp [hv, E7.coord_e, hij.symm, hjk, h1]; ring
        by_cases h3 : l = k
        · subst h3; simp [hv, E7.coord_e, hik.symm, hjk.symm, h1, h2]; ring
        · simp [hv, E7.coord_e, h1, h2, h3]
      simp only [hc]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
    rw [dist_comm, dist_eq_norm, ← hsum, Real.sqrt_sq (norm_nonneg _)]
  · rw [Metric.le_infDist hne]
    intro x hx
    obtain ⟨hxi, hxj, hxk⟩ := (NearAux.mem_cylPlane3 i j k a b c x).1 hx
    rw [dist_eq_norm]
    apply Real.sqrt_le_iff.2
    refine ⟨norm_nonneg _, ?_⟩
    rw [E7.norm_sq_eq]
    have hsub : ({i, j, k} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => E7.coord l (w - x) * E7.coord l (w - x)) hsub
      (fun l _ _ => mul_self_nonneg _)
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at this
    simp only [map_sub, hxi, hxj, hxk] at this ⊢
    nlinarith [this]

theorem arrC_W_coord (fr : ArrFrame) (s : ℝ) (w : E7) (i : Fin 6) :
    arrW fr s w i = fr.X i + s * E7.coord i.succ w := by
  simp [arrW, v16]

theorem arrC_xi_coord (fr : ArrFrame) (s : ℝ) (i : Fin 6) : E7.coord i.succ (arrXi fr s) = fr.X i / s := by
  simp [arrXi, E7.coord_ofFun]

/-- `s · dist(w, own plane j) = √(W₃² + W₄² + (W₅ − 2jL_T)²)`. -/
theorem arrC_ownD (P : Params) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (w : E7) (j : ℤ) :
    s * infDist w (arrOwn P fr s j : Set E7) =
      Real.sqrt (arrW fr s w 3 ^ 2 + arrW fr s w 4 ^ 2 + (arrW fr s w 5 - 2 * j * P.LT) ^ 2) := by
  unfold arrOwn
  rw [arrC_infDist3 4 5 6 (by decide) (by decide) (by decide)]
  have c4 : E7.coord 4 (arrXi fr s) = fr.X 3 / s := arrC_xi_coord fr s 3
  have c5 : E7.coord 5 (arrXi fr s) = fr.X 4 / s := arrC_xi_coord fr s 4
  have c6 : E7.coord 6 (arrXi fr s) = fr.X 5 / s := arrC_xi_coord fr s 5
  have w3 := arrC_W_coord fr s w 3
  have w4 := arrC_W_coord fr s w 4
  have w5 := arrC_W_coord fr s w 5
  have e4 : E7.coord (Fin.succ 3) w = E7.coord 4 w := rfl
  have e5 : E7.coord (Fin.succ 4) w = E7.coord 5 w := rfl
  have e6 : E7.coord (Fin.succ 5) w = E7.coord 6 w := rfl
  rw [e4] at w3; rw [e5] at w4; rw [e6] at w5
  have key : ∀ Q : ℝ, 0 ≤ Q → s * Real.sqrt Q = Real.sqrt (s ^ 2 * Q) := fun Q hQ => by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [key _ (by positivity), c4, c5, c6, w3, w4, w5]
  congr 1
  field_simp
  ring

/-- `s · dist(w, partner plane j) = √(W₁² + W₂² + (W₅ − (2j+1)L_T)²)`. -/
theorem arrC_parD (P : Params) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (w : E7) (j : ℤ) :
    s * infDist w (arrPar P fr s j : Set E7) =
      Real.sqrt (arrW fr s w 1 ^ 2 + arrW fr s w 2 ^ 2 + (arrW fr s w 5 - (2 * j + 1) * P.LT) ^ 2) := by
  unfold arrPar
  rw [arrC_infDist3 2 3 6 (by decide) (by decide) (by decide)]
  have c2 : E7.coord 2 (arrXi fr s) = fr.X 1 / s := arrC_xi_coord fr s 1
  have c3 : E7.coord 3 (arrXi fr s) = fr.X 2 / s := arrC_xi_coord fr s 2
  have c6 : E7.coord 6 (arrXi fr s) = fr.X 5 / s := arrC_xi_coord fr s 5
  have w1 := arrC_W_coord fr s w 1
  have w2 := arrC_W_coord fr s w 2
  have w5 := arrC_W_coord fr s w 5
  have e2 : E7.coord (Fin.succ 1) w = E7.coord 2 w := rfl
  have e3 : E7.coord (Fin.succ 2) w = E7.coord 3 w := rfl
  have e6 : E7.coord (Fin.succ 5) w = E7.coord 6 w := rfl
  rw [e2] at w1; rw [e3] at w2; rw [e6] at w5
  have key : ∀ Q : ℝ, 0 ≤ Q → s * Real.sqrt Q = Real.sqrt (s ^ 2 * Q) := fun Q hQ => by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [key _ (by positivity), c2, c3, c6, w1, w2, w5]
  congr 1
  field_simp
  ring

/-- Perturbation of the Euclidean norm in the last coordinate. -/
theorem arrC_perturb (a b c d : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2 + (c - d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) + |d| := by
  have hS := Real.sqrt_nonneg (a ^ 2 + b ^ 2 + c ^ 2)
  have hS2 := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 by positivity)
  have hc : |c| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h1 : -(c * d) ≤ |c| * |d| := by rw [← abs_mul]; exact neg_le_abs _
  have h2 : |c| * |d| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * |d| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  nlinarith [sq_abs d]

theorem arrC_perturb' (a b c d : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2 + (c - d) ^ 2) + |d| := by
  have := arrC_perturb a b (c - d) (-d)
  simpa using this

theorem arrC_abs_coord (i : Fin 7) (p : E7) : |E7.coord i p| ≤ ‖p‖ := by
  have h1 : ‖p‖ ^ 2 = ∑ j, E7.coord j p * E7.coord j p := E7.norm_sq_eq p
  have h2 : E7.coord i p * E7.coord i p ≤ ∑ j, E7.coord j p * E7.coord j p :=
    Finset.single_le_sum (f := fun j ↦ E7.coord j p * E7.coord j p) (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  have h3 : E7.coord i p ^ 2 ≤ ‖p‖ ^ 2 := by rw [h1]; nlinarith [h2]
  exact abs_le.2 (abs_le_of_sq_le_sq' h3 (norm_nonneg _))

theorem arrC_rPlane_ge_thd (P : Params) (q : PlaneIdx) (y : H) : |(Xpl P.L2 P.L3 P.LT q y).2.2| ≤ rPlane P.L2 P.L3 P.LT q y := by
  unfold rPlane
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (Xpl P.L2 P.L3 P.LT q y).1, sq_nonneg (Xpl P.L2 P.L3 P.LT q y).2.1])

/-- The quadratic (BCH) correction is a small multiple of the distance. -/
theorem arrC_qd_le {L2 LT : ℝ} (hL : 0 < L2) (hLT : 0 ≤ LT) {A B C D T : ℝ} (hA : |A| ≤ 37 / 32 * L2)
    (hB : |B| ≤ 37 / 32 * L2) (hC : |C| ≤ T) (hD : |D| ≤ T) :
    |LT / (2 * L2 * L2) * (A * D + B * C)| ≤ 2 * (LT / L2) * T := by
  have hT : 0 ≤ T := (abs_nonneg _).trans hC
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ LT / (2 * L2 * L2))]
  have h1 : |A * D + B * C| ≤ 37 / 32 * L2 * T + 37 / 32 * L2 * T := by
    calc |A * D + B * C| ≤ |A * D| + |B * C| := abs_add_le _ _
      _ = |A| * |D| + |B| * |C| := by rw [abs_mul, abs_mul]
      _ ≤ 37 / 32 * L2 * T + 37 / 32 * L2 * T := by
        gcongr
  calc LT / (2 * L2 * L2) * |A * D + B * C| ≤ LT / (2 * L2 * L2) * (37 / 32 * L2 * T + 37 / 32 * L2 * T) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (37 / 32) * (LT / L2) * T := by field_simp; ring
    _ ≤ 2 * (LT / L2) * T := by
        have : 0 ≤ (LT / L2) * T := by positivity
        nlinarith

/-- The deleted set of the array model. -/
noncomputable def arrLset (P : Params) (fr : ArrFrame) (s : ℝ) : Set E7 := ⋃ Q ∈ arrL P fr s, (Q : Set E7)

theorem arrC_D_le_own (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) (j : ℤ) :
    infDist w (arrLset P fr s) ≤ infDist w (arrOwn P fr s j : Set E7) := by
  have hne := NearAux.cylPlane3_nonempty 4 5 6 (by decide) (by decide) (by decide)
    (-E7.coord 4 (arrXi fr s)) (-E7.coord 5 (arrXi fr s)) (2 * j * P.LT / s - E7.coord 6 (arrXi fr s))
  refine Metric.infDist_le_infDist_of_subset ?_ hne
  intro x hx
  exact Set.mem_biUnion (x := arrOwn P fr s j) (Or.inl ⟨j, rfl⟩) hx

theorem arrC_D_le_par (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) (j : ℤ) :
    infDist w (arrLset P fr s) ≤ infDist w (arrPar P fr s j : Set E7) := by
  have hne := NearAux.cylPlane3_nonempty 2 3 6 (by decide) (by decide) (by decide)
    (-E7.coord 2 (arrXi fr s)) (-E7.coord 3 (arrXi fr s)) ((2 * j + 1) * P.LT / s - E7.coord 6 (arrXi fr s))
  refine Metric.infDist_le_infDist_of_subset ?_ hne
  intro x hx
  exact Set.mem_biUnion (x := arrPar P fr s j) (Or.inr ⟨j, rfl⟩) hx

theorem arrC_D_approx (P : Params) (fr : ArrFrame) (s : ℝ) (w : E7) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℤ, infDist w (arrOwn P fr s j : Set E7) < infDist w (arrLset P fr s) + ε ∨
      infDist w (arrPar P fr s j : Set E7) < infDist w (arrLset P fr s) + ε := by
  have hne : (arrLset P fr s).Nonempty := by
    have := NearAux.cylPlane3_nonempty 4 5 6 (by decide) (by decide) (by decide)
      (-E7.coord 4 (arrXi fr s)) (-E7.coord 5 (arrXi fr s)) (2 * (0 : ℤ) * P.LT / s - E7.coord 6 (arrXi fr s))
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Set.mem_biUnion (x := arrOwn P fr s 0) (Or.inl ⟨0, rfl⟩) hx⟩
  obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff hne).1 (show infDist w (arrLset P fr s) < _ from lt_add_of_pos_right _ hε)
  obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.1 hy
  rcases hQ with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j, Or.inl ((Metric.infDist_le_dist_of_mem hyQ).trans_lt hd)⟩
  · exact ⟨j, Or.inr ((Metric.infDist_le_dist_of_mem hyQ).trans_lt hd)⟩

theorem arrC_abs_le_sqrt3 (a b c : ℝ) : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∧ |b| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∧
    |c| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg b, sq_nonneg c]), Real.abs_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg c]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])⟩

/-- **Radius of an own-array plane vs. the distance to it**: `|r_q − T_j| ≤ 2 (L_T/L₂) T_j`, `T_j = s·dist(w, own plane j)`. -/
theorem arrC_own_rPlane (P : Params) (hP : P.L2 = P.L3) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (w : E7)
    (hW1 : |arrW fr s w 1| ≤ 37 / 32 * P.L2) (hW2 : |arrW fr s w 2| ≤ 37 / 32 * P.L2) (q : PlaneIdx)
    (hF : q.F = fr.F) (ha : q.a = fr.a₀) (hb : q.b = fr.b₀) (j : ℤ) (hc : q.c = fr.c₀ + 2 * j) :
    |rPlane P.L2 P.L3 P.LT q (arrPt P fr s w) - s * infDist w (arrOwn P fr s j : Set E7)| ≤
      2 * (P.LT / P.L2) * (s * infDist w (arrOwn P fr s j : Set E7)) := by
  obtain ⟨x1, x2, x3⟩ := arrC_own P fr s w q hF ha hb
  rw [arrC_ownD P fr hs w j]
  have hcj : (fr.c₀ : ℝ) - q.c = -(2 * (j : ℝ)) := by rw [hc]; push_cast; ring
  rw [hcj] at x3
  set a := arrW fr s w 3
  set b := arrW fr s w 4
  set C := arrW fr s w 5 - 2 * j * P.LT
  set qd := P.LT / (2 * P.L2 * P.L3) * (arrW fr s w 1 * arrW fr s w 4 + arrW fr s w 2 * arrW fr s w 3) with hqd
  have hr : rPlane P.L2 P.L3 P.LT q (arrPt P fr s w) = Real.sqrt (a ^ 2 + b ^ 2 + (C - qd) ^ 2) := by
    unfold rPlane; rw [x1, x2, x3]; congr 1; ring
  rw [hr]
  obtain ⟨ha', hb', -⟩ := arrC_abs_le_sqrt3 a b C
  have hq : |qd| ≤ 2 * (P.LT / P.L2) * Real.sqrt (a ^ 2 + b ^ 2 + C ^ 2) := by
    rw [hqd, ← hP]
    exact arrC_qd_le P.L2_pos P.LT_pos.le hW1 hW2 ha' hb'
  have h1 := arrC_perturb a b C qd
  have h2 := arrC_perturb' a b C qd
  rw [abs_le]; constructor <;> linarith

/-- Same for a partner-array plane. -/
theorem arrC_par_rPlane (P : Params) (hP : P.L2 = P.L3) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (w : E7)
    (hW3 : |arrW fr s w 3| ≤ 37 / 32 * P.L2) (hW4 : |arrW fr s w 4| ≤ 37 / 32 * P.L2) (q : PlaneIdx)
    (hF : q.F = parFam fr.F) (ha : q.a = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).1)
    (hb : q.b = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.1) (j : ℤ)
    (hc : q.c = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.2 + (2 * j + 1)) :
    |rPlane P.L2 P.L3 P.LT q (arrPt P fr s w) - s * infDist w (arrPar P fr s j : Set E7)| ≤
      2 * (P.LT / P.L2) * (s * infDist w (arrPar P fr s j : Set E7)) := by
  obtain ⟨σ1, σ2, hσ1, hσ2, x1, x2, x3⟩ := arrC_par P fr s w q hF ha hb
  rw [arrC_parD P fr hs w j]
  have hcj : ((q.c - (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.2 : ℤ) : ℝ) = 2 * (j : ℝ) + 1 := by
    rw [hc]; push_cast; ring
  rw [hcj] at x3
  set a := arrW fr s w 1
  set b := arrW fr s w 2
  set C := arrW fr s w 5 - (2 * j + 1) * P.LT
  set qd := P.LT / (2 * P.L2 * P.L3) * (arrW fr s w 1 * arrW fr s w 4 + arrW fr s w 2 * arrW fr s w 3) with hqd
  have hr : rPlane P.L2 P.L3 P.LT q (arrPt P fr s w) = Real.sqrt (a ^ 2 + b ^ 2 + (C - (-qd)) ^ 2) := by
    unfold rPlane; rw [x1, x2, x3]; congr 1
    have s1 : σ1 ^ 2 = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
    have s2 : σ2 ^ 2 = 1 := by rcases hσ2 with rfl | rfl <;> norm_num
    rw [mul_pow, mul_pow, s1, s2]; ring
  rw [hr]
  obtain ⟨ha', hb', -⟩ := arrC_abs_le_sqrt3 a b C
  have hq : |-qd| ≤ 2 * (P.LT / P.L2) * Real.sqrt (a ^ 2 + b ^ 2 + C ^ 2) := by
    rw [abs_neg, hqd, ← hP]
    have := arrC_qd_le P.L2_pos P.LT_pos.le hW4 hW3 hb' ha'
    have e : arrW fr s w 4 * a + arrW fr s w 3 * b = a * arrW fr s w 4 + b * arrW fr s w 3 := by ring
    rw [e] at this
    exact this
  have h1 := arrC_perturb a b C (-qd)
  have h2 := arrC_perturb' a b C (-qd)
  rw [abs_le]; constructor <;> linarith

theorem arrC_key {c M T ε s : ℝ} (hc : 0 < c) (hs : 0 < s) (hT : T < M + s * (ε / (c * s))) : c * T ≤ c * M + ε := by
  have e : c * (s * (ε / (c * s))) = ε := by field_simp
  have := mul_le_mul_of_nonneg_left hT.le hc.le
  linarith

set_option maxHeartbeats 1600000 in
/-- **Radius of the array points (pure form).** Relative error `2 L_T/L₂` against `s · dist(w, L)`. -/
theorem arrC_rmin (P : Params) (hP : P.L2 = P.L3) (hLT : 4 * P.LT ≤ P.L2) (fr : ArrFrame)
    (h1 : fr.a₀ % 2 = 0) (h2 : fr.b₀ % 2 = 0) (h3 : fr.a₁ % 2 = 1) (h4 : fr.b₁ % 2 = 1) (h5 : fr.c₀ % 2 = 0)
    (hX1 : |fr.X 1| ≤ P.L2) (hX2 : |fr.X 2| ≤ P.L2) {s : ℝ} (hs : 0 < s) {Rm : ℝ} (hRm : 2 ≤ Rm)
    (hfar : 8 * (Rm + 2) * s ≤ P.L2)
    (hq : ∃ q : PlaneIdx, q.F = fr.F ∧ q.a = fr.a₀ ∧ q.b = fr.b₀ ∧ q.c = fr.c₀ ∧
      rPlane P.L2 P.L3 P.LT q (arrPt P fr s 0) = s)
    (w : E7) (hw : ‖w‖ ≤ Rm + 3) :
    (1 - 2 * (P.LT / P.L2)) * (s * infDist w (arrLset P fr s)) ≤ rmin P.L2 P.L3 P.LT (arrPt P fr s w) ∧
    rmin P.L2 P.L3 P.LT (arrPt P fr s w) ≤ (1 + 2 * (P.LT / P.L2)) * (s * infDist w (arrLset P fr s)) := by
  have hL := P.L2_pos
  have hLT0 := P.LT_pos
  have hf0 : 0 ≤ P.LT / P.L2 := by positivity
  have hf4 : P.LT / P.L2 ≤ 1 / 4 := by rw [div_le_iff₀ hL]; linarith
  have hs32 : s ≤ P.L2 / 32 := by nlinarith
  have hSw : s * (Rm + 3) ≤ 5 / 32 * P.L2 := by nlinarith
  have hwc : ∀ l : Fin 7, |s * E7.coord l w| ≤ 5 / 32 * P.L2 := fun l => by
    rw [abs_mul, abs_of_pos hs]
    calc s * |E7.coord l w| ≤ s * ‖w‖ := by gcongr; exact arrC_abs_coord l w
      _ ≤ s * (Rm + 3) := by gcongr
      _ ≤ _ := hSw
  have hWc : ∀ i : Fin 6, |arrW fr s w i - fr.X i| ≤ 5 / 32 * P.L2 := fun i => by
    rw [arrC_W_coord]; simpa using hwc i.succ
  -- the frame at `w = 0`
  obtain ⟨q, hqF, hqa, hqb, hqc, hq0⟩ := hq
  obtain ⟨o1, o2, o3⟩ := arrC_own P fr s 0 q hqF hqa hqb
  have hW0 : ∀ i : Fin 6, arrW fr s 0 i = fr.X i := fun i => by rw [arrC_W_coord]; simp
  have hqcR : (fr.c₀ : ℝ) - q.c = 0 := by rw [hqc]; ring
  rw [hW0, hqcR] at o3
  simp only [hW0] at o1 o2 o3
  have hX3 : |fr.X 3| ≤ s := by
    have := arrC_rPlane_ge_fst P q (arrPt P fr s 0); rw [o1, hq0] at this; exact this
  have hX4 : |fr.X 4| ≤ s := by
    have := arrC_rPlane_ge_snd P q (arrPt P fr s 0); rw [o2, hq0] at this; exact this
  have hX5' : |fr.X 5 + P.LT * 0 - P.LT / (2 * P.L2 * P.L3) * (fr.X 1 * fr.X 4 + fr.X 2 * fr.X 3)| ≤ s := by
    have := arrC_rPlane_ge_thd P q (arrPt P fr s 0); rw [o3, hq0] at this; exact this
  have hqd0 : |P.LT / (2 * P.L2 * P.L3) * (fr.X 1 * fr.X 4 + fr.X 2 * fr.X 3)| ≤ 2 * (P.LT / P.L2) * s := by
    rw [← hP]; exact arrC_qd_le hL hLT0.le (by linarith [hX1]) (by linarith [hX2]) hX3 hX4
  have hX5 : |fr.X 5| ≤ 3 / 2 * s := by
    have e : fr.X 5 = (fr.X 5 + P.LT * 0 - P.LT / (2 * P.L2 * P.L3) * (fr.X 1 * fr.X 4 + fr.X 2 * fr.X 3)) +
        P.LT / (2 * P.L2 * P.L3) * (fr.X 1 * fr.X 4 + fr.X 2 * fr.X 3) := by ring
    rw [e]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ s + 2 * (P.LT / P.L2) * s := add_le_add hX5' hqd0
      _ ≤ 3 / 2 * s := by nlinarith
  have hW1 : |arrW fr s w 1| ≤ 37 / 32 * P.L2 := by
    have := hWc 1; have := abs_sub_abs_le_abs_sub (arrW fr s w 1) (fr.X 1); linarith
  have hW2 : |arrW fr s w 2| ≤ 37 / 32 * P.L2 := by
    have := hWc 2; have := abs_sub_abs_le_abs_sub (arrW fr s w 2) (fr.X 2); linarith
  have hW3 : |arrW fr s w 3| ≤ 3 / 16 * P.L2 := by
    have := hWc 3; have := abs_sub_abs_le_abs_sub (arrW fr s w 3) (fr.X 3); linarith
  have hW4 : |arrW fr s w 4| ≤ 3 / 16 * P.L2 := by
    have := hWc 4; have := abs_sub_abs_le_abs_sub (arrW fr s w 4) (fr.X 4); linarith
  have hW5 : |arrW fr s w 5| ≤ 13 / 64 * P.L2 := by
    have := hWc 5; have := abs_sub_abs_le_abs_sub (arrW fr s w 5) (fr.X 5); linarith
  have hW3' : |arrW fr s w 3| ≤ 37 / 32 * P.L2 := by linarith
  have hW4' : |arrW fr s w 4| ≤ 37 / 32 * P.L2 := by linarith
  -- `s · D` is small
  have hM0 : 0 ≤ s * infDist w (arrLset P fr s) := mul_nonneg hs.le Metric.infDist_nonneg
  have hMle : s * infDist w (arrLset P fr s) ≤ 37 / 64 * P.L2 := by
    have h0 := mul_le_mul_of_nonneg_left (arrC_D_le_own P fr s w 0) hs.le
    rw [arrC_ownD P fr hs w 0] at h0
    have h6 : Real.sqrt (arrW fr s w 3 ^ 2 + arrW fr s w 4 ^ 2 + (arrW fr s w 5 - 2 * ((0 : ℤ) : ℝ) * P.LT) ^ 2) ≤
        |arrW fr s w 3| + |arrW fr s w 4| + |arrW fr s w 5| := by
      apply Real.sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero]
      nlinarith [sq_abs (arrW fr s w 3), sq_abs (arrW fr s w 4), sq_abs (arrW fr s w 5), abs_nonneg (arrW fr s w 3),
        abs_nonneg (arrW fr s w 4), abs_nonneg (arrW fr s w 5)]
    linarith
  have hDown : ∀ T : ℝ, s * infDist w (arrLset P fr s) ≤ T ↔ s * infDist w (arrLset P fr s) ≤ T := fun _ => Iff.rfl
  generalize hM : s * infDist w (arrLset P fr s) = M at hM0 hMle ⊢
  constructor
  · unfold rmin
    refine le_ciInf (fun p => ?_)
    have hone : (1 - 2 * (P.LT / P.L2)) * M ≤ M := by nlinarith
    rcases arrC_far P hP fr s w h1 h2 h3 h4 hW1 hW2 hW3 hW4 p with hfp | ⟨hF, ha, hb⟩ | ⟨hF, ha, hb⟩
    · linarith
    · have hpc : p.c % 2 = 0 := p.par.2.2
      obtain ⟨j, hj⟩ : ∃ j : ℤ, p.c = fr.c₀ + 2 * j := ⟨(p.c - fr.c₀) / 2, by omega⟩
      have hb' := arrC_own_rPlane P hP fr hs w hW1 hW2 p hF ha hb j hj
      have hTM : M ≤ s * infDist w (arrOwn P fr s j : Set E7) := hM ▸ mul_le_mul_of_nonneg_left (arrC_D_le_own P fr s w j) hs.le
      rw [abs_le] at hb'
      have h12 : 0 ≤ 1 - 2 * (P.LT / P.L2) := by linarith
      have := mul_le_mul_of_nonneg_left hTM h12
      linarith [hb'.1, hb'.2]
    · have hpc : p.c % 2 = 0 := p.par.2.2
      have hev := (arrC_parLab_even fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁ h1 h2 h3 h4 h5 0).2.2
      obtain ⟨j, hj⟩ : ∃ j : ℤ, p.c = (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.2 + (2 * j + 1) :=
        ⟨(p.c - (parLab fr.F fr.a₀ fr.b₀ fr.c₀ fr.a₁ fr.b₁).2.2 - 1) / 2, by omega⟩
      have hb' := arrC_par_rPlane P hP fr hs w hW3' hW4' p hF ha hb j hj
      have hTM : M ≤ s * infDist w (arrPar P fr s j : Set E7) := hM ▸ mul_le_mul_of_nonneg_left (arrC_D_le_par P fr s w j) hs.le
      rw [abs_le] at hb'
      have h12 : 0 ≤ 1 - 2 * (P.LT / P.L2) := by linarith
      have := mul_le_mul_of_nonneg_left hTM h12
      linarith [hb'.1, hb'.2]
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hc' : 0 < 1 + 2 * (P.LT / P.L2) := by linarith
    have hc : 0 < (1 + 2 * (P.LT / P.L2)) * s := mul_pos hc' hs
    obtain ⟨j, hj⟩ := arrC_D_approx P fr s w (show 0 < ε / ((1 + 2 * (P.LT / P.L2)) * s) from div_pos hε hc)
    have key := fun T (hT : T < M + s * (ε / ((1 + 2 * (P.LT / P.L2)) * s))) => arrC_key hc' hs hT
    rcases hj with hj | hj
    · have hlt : s * infDist w (arrOwn P fr s j : Set E7) < M + s * (ε / ((1 + 2 * (P.LT / P.L2)) * s)) := by
        have h := mul_lt_mul_of_pos_left hj hs; rw [mul_add] at h; rw [← hM]; exact h
      have hb' := arrC_own_rPlane P hP fr hs w hW1 hW2 (ownPl fr h1 h2 h5 j) rfl rfl rfl j rfl
      rw [abs_le] at hb'
      have hr := rmin_le_rPlane P.L2 P.L3 P.LT (ownPl fr h1 h2 h5 j) (arrPt P fr s w)
      have := key _ hlt
      linarith [hb'.1, hb'.2]
    · have hlt : s * infDist w (arrPar P fr s j : Set E7) < M + s * (ε / ((1 + 2 * (P.LT / P.L2)) * s)) := by
        have h := mul_lt_mul_of_pos_left hj hs; rw [mul_add] at h; rw [← hM]; exact h
      have hb' := arrC_par_rPlane P hP fr hs w hW3' hW4' (parPl fr h1 h2 h3 h4 h5 j) rfl rfl rfl j rfl
      rw [abs_le] at hb'
      have hr := rmin_le_rPlane P.L2 P.L3 P.LT (parPl fr h1 h2 h3 h4 h5 j) (arrPt P fr s w)
      have := key _ hlt
      linarith [hb'.1, hb'.2]

end Approx
end EinsteinSmallDiameter
