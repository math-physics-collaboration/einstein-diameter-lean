import EinsteinSmallDiameter.Construction.HSmooth
import EinsteinSmallDiameter.Nil.Transport
import EinsteinSmallDiameter.Nil.Transport2
import EinsteinSmallDiameter.Nil.Transverse

/-!
# Transverse radii of the planes, the radius `r`, and disjointness of the tubes

The transverse-coordinates lemma,
the separation lemma for the planes, and the definition of `r_P`, `r_F`, `r`.

**Indexing of the planes.** Every plane is `Φ_F(P₀)` for a unique family `F` and a unique plane
`P₀ = plane F0 a b c` of the family `σ` (`F0.par a b c`, i.e. `a, b, c` even); this is
the affine transport lemma / the lemma on the planes, (a) (Lean `lem_planes_a`). A plane is therefore indexed by
`PlaneIdx` = (family, even labels). Its transverse coordinates are those of `P₀` transported by
`Φ_F` (as for the potentials), and the transverse coordinates of
`P₀ = (0,0,0,a,b,c)·N_σ` are those of `N_σ` after left translation (transverse-coordinates lemma):
`X_{F,abc}(y) = X_{N_σ}((0,0,0,a,b,c)⁻¹ · Φ_F⁻¹(y))`, `X_{N_σ} = XP L₂ L₃ L_T`.
-/

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil

/-- A plane, indexed by its family `F` and the even labels `(a,b,c)` of the plane `Φ_F⁻¹(P)` of the
family `σ`. -/
structure PlaneIdx where
  /-- The family. -/
  F : Fam
  a : ℤ
  b : ℤ
  c : ℤ
  /-- The labels are those of a plane of the family `σ` (all even). -/
  par : Fam.F0.par a b c

instance : Nonempty PlaneIdx := ⟨⟨Fam.F0, 0, 0, 0, by simp [Fam.par]⟩⟩

/-- The plane with index `p`: `Φ_F(plane F0 a b c)`. -/
def PlaneIdx.toSet (p : PlaneIdx) : Set H := (Phi p.F : H → H) '' plane Fam.F0 p.a p.b p.c

/-- The transverse coordinates `X_P ∈ ℝ³` of the plane `p` (transverse-coordinates lemma, transported by
`Φ_F`): `X_{F,abc}(y) = XP L₂ L₃ L_T ((0,0,0,a,b,c)⁻¹ · Φ_F⁻¹ y)`. -/
def Xpl (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) : ℝ × ℝ × ℝ :=
  XP L2 L3 LT ((⟨0, 0, 0, p.a, p.b, p.c⟩ : H)⁻¹ * ((Phi p.F)⁻¹ y))

/-- The transverse radius `r_P = |X_P|` (Euclidean norm of the three transverse coordinates). -/
noncomputable def rPlane (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) : ℝ :=
  Real.sqrt ((Xpl L2 L3 LT p y).1 ^ 2 + (Xpl L2 L3 LT p y).2.1 ^ 2 + (Xpl L2 L3 LT p y).2.2 ^ 2)

theorem rPlane_nonneg (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) : 0 ≤ rPlane L2 L3 LT p y :=
  Real.sqrt_nonneg _

/-- The radius `r = min_P r_P` on `H` (`r = min_F r_F`). -/
noncomputable def rmin (L2 L3 LT : ℝ) (y : H) : ℝ := ⨅ p : PlaneIdx, rPlane L2 L3 LT p y

theorem rmin_nonneg (L2 L3 LT : ℝ) (y : H) : 0 ≤ rmin L2 L3 LT y :=
  le_ciInf fun p => rPlane_nonneg L2 L3 LT p y

theorem bddBelow_rPlane (L2 L3 LT : ℝ) (y : H) :
    BddBelow (Set.range fun p : PlaneIdx => rPlane L2 L3 LT p y) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact rPlane_nonneg L2 L3 LT p y⟩

theorem rmin_le_rPlane (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) :
    rmin L2 L3 LT y ≤ rPlane L2 L3 LT p y :=
  ciInf_le (bddBelow_rPlane L2 L3 LT y) p

/-- First transverse coordinate of `Xpl`, in the coordinates `z = Φ_F⁻¹ y`. -/
theorem Xpl_fst (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) :
    (Xpl L2 L3 LT p y).1 = L2 * ((Phi p.F)⁻¹ y).y4 - L2 * p.a := by
  simp only [Xpl, XP, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, H.inv_y2, H.inv_y3, H.inv_y4, H.inv_y5, H.inv_y6]; ring

/-- Second transverse coordinate of `Xpl`. -/
theorem Xpl_snd (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) :
    (Xpl L2 L3 LT p y).2.1 = L3 * ((Phi p.F)⁻¹ y).y5 - L3 * p.b := by
  simp only [Xpl, XP, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, H.inv_y2, H.inv_y3, H.inv_y4, H.inv_y5, H.inv_y6]; ring

/-- Third transverse coordinate of `Xpl`. -/
theorem Xpl_thd (L2 L3 LT : ℝ) (p : PlaneIdx) (y : H) :
    (Xpl L2 L3 LT p y).2.2 = LT * (((Phi p.F)⁻¹ y).y6 - p.c - ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a)) := by
  simp only [Xpl, XP, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, H.inv_y2, H.inv_y3, H.inv_y4, H.inv_y5, H.inv_y6]; ring


/-- **Lemma (C7).** For positive lengths, `r_P(y) = 0` exactly on the plane `P`.

Proof plan: `Real.sqrt_eq_zero'`, sum of squares zero iff each is zero; `XP L₂ L₃ L_T z = 0` iff
`z ∈ N_σ = plane F0 0 0 0` (`XP` formula, `mem_N0_iff`); `z = g⁻¹ · Φ_F⁻¹ y` with
`g = (0,0,0,a,b,c)`; `g · N_σ = plane F0 a b c` (`plane_F0_coset`, in `Nil/Coset.lean`, or direct
computation with `H.mul_y*`); then apply `Φ_F` (`Equiv.Perm.apply_inv_self`). -/
theorem rPlane_eq_zero_iff {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT)
    (p : PlaneIdx) (y : H) : rPlane L2 L3 LT p y = 0 ↔ y ∈ p.toSet := by
  rw [rPlane, Real.sqrt_eq_zero']
  rw [Xpl_fst, Xpl_snd, Xpl_thd]
  set x := (Phi p.F)⁻¹ y with hx
  have hy : y ∈ p.toSet ↔ x ∈ plane Fam.F0 p.a p.b p.c := by
    constructor
    · rintro ⟨x', hx', rfl⟩
      simpa [hx] using hx'
    · intro h
      exact ⟨x, h, by simp [hx]⟩
  rw [hy]
  constructor
  · intro h
    have e1 : L2 * x.y4 - L2 * p.a = 0 := by nlinarith [sq_nonneg (L2 * x.y4 - L2 * p.a), sq_nonneg (L3 * x.y5 - L3 * p.b), sq_nonneg (LT * (x.y6 - p.c - x.y2 * (x.y5 - p.b) - x.y3 * (x.y4 - p.a)))]
    have e2 : L3 * x.y5 - L3 * p.b = 0 := by nlinarith [sq_nonneg (L2 * x.y4 - L2 * p.a), sq_nonneg (L3 * x.y5 - L3 * p.b), sq_nonneg (LT * (x.y6 - p.c - x.y2 * (x.y5 - p.b) - x.y3 * (x.y4 - p.a)))]
    have e3 : LT * (x.y6 - p.c - x.y2 * (x.y5 - p.b) - x.y3 * (x.y4 - p.a)) = 0 := by nlinarith [sq_nonneg (L2 * x.y4 - L2 * p.a), sq_nonneg (L3 * x.y5 - L3 * p.b), sq_nonneg (LT * (x.y6 - p.c - x.y2 * (x.y5 - p.b) - x.y3 * (x.y4 - p.a)))]
    have a4 : x.y4 = p.a := by
      have := mul_left_cancel₀ h2.ne' (show L2 * x.y4 = L2 * p.a by linarith); exact this
    have a5 : x.y5 = p.b := by
      have := mul_left_cancel₀ h3.ne' (show L3 * x.y5 = L3 * p.b by linarith); exact this
    have a6 : x.y6 = p.c := by
      have := (mul_eq_zero.mp e3).resolve_left hT.ne'
      rw [a4, a5] at this
      linarith
    exact ⟨a4, a5, a6⟩
  · rintro ⟨a4, a5, a6⟩
    rw [a4, a5, a6]
    simp

/-- **Lemma (C4).** The planes of the table are exactly the sets `p.toSet`
(affine transport lemma and the lemma on the planes, (a)).

Proof plan: `lem_planes_a` (in `Nil/Transport.lean`) states that `Φ_F` maps the planes of the
family `σ` bijectively onto the planes of the family `F`; unfold `planeSet`, `PlaneIdx.toSet`
and use it in both directions (for `F0`, `Phi F0 = 1`). -/
theorem planeSet_eq_iUnion : planeSet = ⋃ p : PlaneIdx, p.toSet := by
  ext y
  simp only [planeSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨F, a, b, c, hpar, hy⟩
    have hmem : plane F a b c ∈ {P | ∃ a b c : ℤ, F.par a b c ∧ P = plane F a b c} := ⟨a, b, c, hpar, rfl⟩
    rw [← lem_planes_a F] at hmem
    obtain ⟨Q, ⟨a0, b0, c0, h0, rfl⟩, hQ⟩ := hmem
    refine ⟨⟨F, a0, b0, c0, h0⟩, ?_⟩
    simp only [PlaneIdx.toSet]
    rw [show (Phi F : H → H) '' plane Fam.F0 a0 b0 c0 = (fun P : Set H => Phi F '' P) (plane Fam.F0 a0 b0 c0) from rfl, hQ]
    exact hy
  · rintro ⟨p, hp⟩
    have hmem : (fun P : Set H => Phi p.F '' P) (plane Fam.F0 p.a p.b p.c) ∈ {P | ∃ a b c : ℤ, p.F.par a b c ∧ P = plane p.F a b c} := by
      rw [← lem_planes_a p.F]
      exact ⟨_, ⟨p.a, p.b, p.c, p.par, rfl⟩, rfl⟩
    obtain ⟨a, b, c, hpar, hE⟩ := hmem
    exact ⟨p.F, a, b, c, hpar, by rw [← hE]; exact hp⟩

/-- `Φ_{σθ₃}⁻¹` is the explicit polynomial `Phi3inv`. -/
theorem Phi_inv_F3 (y : H) : (Phi Fam.F3)⁻¹ y = Phi3inv y := by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (Phi3_inv y).symm
/-- `Φ_{σθ₁}⁻¹` is the explicit polynomial `Phi1inv`. -/
theorem Phi_inv_F1 (y : H) : (Phi Fam.F1)⁻¹ y = Phi1inv y := by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (Phi1_inv y).symm
/-- `Φ_{σθ₂}⁻¹` is the explicit polynomial `Phi2inv`. -/
theorem Phi_inv_F2 (y : H) : (Phi Fam.F2)⁻¹ y = Phi2inv y := by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (Phi2_inv y).symm
/-- `Φ_σ = 1`. -/
theorem Phi_inv_F0 (y : H) : (Phi Fam.F0)⁻¹ y = y := by
  simp [Phi]

/-- The three tube conditions in the coordinates `z = Φ_F⁻¹ y`. -/
theorem tube_bounds {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (y : H) (hp : rPlane L2 L3 LT p y < LT / 4) :
    |((Phi p.F)⁻¹ y).y4 - p.a| < 1 / 16 ∧ |((Phi p.F)⁻¹ y).y5 - p.b| < 1 / 16 ∧
    |((Phi p.F)⁻¹ y).y6 - p.c - ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a)| < 1 / 4 := by
  have hL2 : 0 < L2 := by linarith
  have hL3 : 0 < L3 := by linarith
  rw [rPlane, Real.sqrt_lt' (by linarith)] at hp
  rw [Xpl_fst, Xpl_snd, Xpl_thd] at hp
  set A := L2 * ((Phi p.F)⁻¹ y).y4 - L2 * p.a with hA
  set B := L3 * ((Phi p.F)⁻¹ y).y5 - L3 * p.b with hB
  set C := LT * (((Phi p.F)⁻¹ y).y6 - p.c - ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a)) with hC
  have hA' : |A| < LT / 4 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg B, sq_nonneg C]) (by linarith)
  have hB' : |B| < LT / 4 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg A, sq_nonneg C]) (by linarith)
  have hC' : |C| < LT / 4 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg A, sq_nonneg B]) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have : A = L2 * (((Phi p.F)⁻¹ y).y4 - p.a) := by rw [hA]; ring
    rw [this, abs_mul, abs_of_pos hL2] at hA'
    rw [← mul_lt_mul_iff_of_pos_left hL2]
    nlinarith [abs_nonneg (((Phi p.F)⁻¹ y).y4 - p.a)]
  · have : B = L3 * (((Phi p.F)⁻¹ y).y5 - p.b) := by rw [hB]; ring
    rw [this, abs_mul, abs_of_pos hL3] at hB'
    rw [← mul_lt_mul_iff_of_pos_left hL3]
    nlinarith [abs_nonneg (((Phi p.F)⁻¹ y).y5 - p.b)]
  · rw [hC, abs_mul, abs_of_pos hT] at hC'
    nlinarith [abs_nonneg (((Phi p.F)⁻¹ y).y6 - p.c - ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a))]

/-- Rewriting inside an absolute value bound. -/
theorem abs_lt_of_eq' {u v r : ℝ} (h : |u| < r) (e : u = v) : |v| < r := e ▸ h

/-- Two integers within `1/16` of the same real number coincide. -/
theorem int_eq_of_close (x : ℝ) (m n : ℤ) (h1 : |x - m| < 1 / 16) (h2 : |x - n| < 1 / 16) :
    m = n := by
  by_contra hne
  have h3 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have h4 : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast h3
  have h5 : |(m : ℝ) - n| ≤ |x - m| + |x - n| := by
    calc |(m : ℝ) - n| = |(x - n) - (x - m)| := by ring_nf
      _ ≤ |x - n| + |x - m| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

/-- Tube condition of a plane of the family `σ`, in the coordinates of `y`. -/
theorem tube_F0 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F0) (y : H) (hp : rPlane L2 L3 LT p y < LT / 4) :
    |y.y4 - p.a| < 1 / 16 ∧ |y.y5 - p.b| < 1 / 16 ∧
    |y.y6 - p.c - y.y2 * (y.y5 - p.b) - y.y3 * (y.y4 - p.a)| < 1 / 4 := by
  have := tube_bounds hT h2 h3 p y hp
  rw [hF, Phi_inv_F0] at this
  exact this

/-- Tube condition of a plane of the family `σθ₃`, in the coordinates of `y` (simplified). -/
theorem tube_F3 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F3) (y : H) (hp : rPlane L2 L3 LT p y < LT / 4) :
    |y.y2 - 1 - p.a| < 1 / 16 ∧ |y.y3 - 1 - p.b| < 1 / 16 ∧
    |y.y6 - p.c + p.a * (1 - y.y5) + p.b * (1 - y.y4) - 1 - y.y4 - y.y5| < 1 / 4 := by
  obtain ⟨h4, h5, h6⟩ := tube_bounds hT h2 h3 p y hp
  rw [hF, Phi_inv_F3] at h4 h5 h6
  refine ⟨abs_lt_of_eq' h4 ?_, abs_lt_of_eq' h5 ?_, abs_lt_of_eq' h6 ?_⟩ <;> simp only [Phi3inv] <;> ring

/-- Tube condition of a plane of the family `σθ₁`, in the coordinates of `y` (simplified). -/
theorem tube_F1 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F1) (y : H) (hp : rPlane L2 L3 LT p y < LT / 4) :
    |y.y2 - p.a| < 1 / 16 ∧ |1 - y.y5 - p.b| < 1 / 16 ∧
    |y.y1 - p.c + y.y4 * (1 - y.y5 - p.b) + p.a - p.a * y.y3| < 1 / 4 := by
  obtain ⟨h4, h5, h6⟩ := tube_bounds hT h2 h3 p y hp
  rw [hF, Phi_inv_F1] at h4 h5 h6
  refine ⟨abs_lt_of_eq' h4 ?_, abs_lt_of_eq' h5 ?_, abs_lt_of_eq' h6 ?_⟩ <;> simp only [Phi1inv] <;> ring

/-- Tube condition of a plane of the family `σθ₂`, in the coordinates of `y` (simplified). -/
theorem tube_F2 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F2) (y : H) (hp : rPlane L2 L3 LT p y < LT / 4) :
    |y.y4 - 1 - p.a| < 1 / 16 ∧ |y.y3 - p.b| < 1 / 16 ∧
    |y.y1 - y.y3 - p.c - (y.y2 - 1) * (y.y3 - p.b) - y.y5 - p.a * y.y5| < 1 / 4 := by
  obtain ⟨h4, h5, h6⟩ := tube_bounds hT h2 h3 p y hp
  rw [hF, Phi_inv_F2] at h4 h5 h6
  refine ⟨abs_lt_of_eq' h4 ?_, abs_lt_of_eq' h5 ?_, abs_lt_of_eq' h6 ?_⟩ <;> simp only [Phi2inv] <;> ring

/-- Two integers at real distance `< 1` coincide. -/
theorem int_eq_of_abs_lt_one {m n : ℤ} (h : |(m : ℝ) - n| < 1) : m = n := by
  by_contra hne
  have h3 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have h4 : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast h3
  linarith

/-- Two different planes of the same family have disjoint tubes (separation lemma for the planes, case (a), in coordinates). -/
theorem tubes_same_family {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hF : p.F = q.F) (hpq : p ≠ q) (y : H) (hp : rPlane L2 L3 LT p y < LT / 4)
    (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  obtain ⟨p4, p5, p6⟩ := tube_bounds hT h2 h3 p y hp
  obtain ⟨q4, q5, q6⟩ := tube_bounds hT h2 h3 q y hq
  rw [← hF] at q4 q5 q6
  have ha : p.a = q.a := int_eq_of_close _ _ _ p4 q4
  have hb : p.b = q.b := int_eq_of_close _ _ _ p5 q5
  have ha' : (p.a : ℝ) = q.a := by exact_mod_cast ha
  have hb' : (p.b : ℝ) = q.b := by exact_mod_cast hb
  rw [← ha', ← hb'] at q6
  have hc : p.c = q.c := by
    apply int_eq_of_abs_lt_one
    rw [abs_lt] at p6 q6 ⊢
    constructor <;> nlinarith [p6.1, p6.2, q6.1, q6.2]
  apply hpq
  rcases p with ⟨F, a, b, c, hpar⟩
  rcases q with ⟨F', a', b', c', hpar'⟩
  simp only at hF ha hb hc
  subst hF ha hb hc
  rfl

/-- Tubes of a `σ`-plane and a `σθ₁`-plane are disjoint (parity of `y⁵`). -/
theorem tubes_cross01 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F0) (hqF : q.F = Fam.F1) (y : H)
    (hp : rPlane L2 L3 LT p y < LT / 4) (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  obtain ⟨-, p5, -⟩ := tube_F0 hT h2 h3 p hpF y hp
  obtain ⟨-, q5, -⟩ := tube_F1 hT h2 h3 q hqF y hq
  have : p.b = 1 - q.b := by
    refine int_eq_of_close y.y5 _ _ p5 ?_
    rw [abs_lt] at q5 ⊢; push_cast; constructor <;> linarith [q5.1, q5.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σ`-plane and a `σθ₂`-plane are disjoint (parity of `y⁴`). -/
theorem tubes_cross02 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F0) (hqF : q.F = Fam.F2) (y : H)
    (hp : rPlane L2 L3 LT p y < LT / 4) (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  obtain ⟨p4, -, -⟩ := tube_F0 hT h2 h3 p hpF y hp
  obtain ⟨q4, -, -⟩ := tube_F2 hT h2 h3 q hqF y hq
  have : p.a = 1 + q.a := by
    refine int_eq_of_close y.y4 _ _ p4 ?_
    rw [abs_lt] at q4 ⊢; push_cast; constructor <;> linarith [q4.1, q4.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σθ₁`-plane and a `σθ₃`-plane are disjoint (parity of `y²`). -/
theorem tubes_cross13 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F1) (hqF : q.F = Fam.F3) (y : H)
    (hp : rPlane L2 L3 LT p y < LT / 4) (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  obtain ⟨p2, -, -⟩ := tube_F1 hT h2 h3 p hpF y hp
  obtain ⟨q2, -, -⟩ := tube_F3 hT h2 h3 q hqF y hq
  have : p.a = 1 + q.a := by
    refine int_eq_of_close y.y2 _ _ p2 ?_
    rw [abs_lt] at q2 ⊢; push_cast; constructor <;> linarith [q2.1, q2.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σθ₂`-plane and a `σθ₃`-plane are disjoint (parity of `y³`). -/
theorem tubes_cross23 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F2) (hqF : q.F = Fam.F3) (y : H)
    (hp : rPlane L2 L3 LT p y < LT / 4) (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  obtain ⟨-, p3, -⟩ := tube_F2 hT h2 h3 p hpF y hp
  obtain ⟨-, q3, -⟩ := tube_F3 hT h2 h3 q hqF y hq
  have : p.b = 1 + q.b := by
    refine int_eq_of_close y.y3 _ _ p3 ?_
    rw [abs_lt] at q3 ⊢; push_cast; constructor <;> linarith [q3.1, q3.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σ`-plane and a `σθ₃`-plane are disjoint (the odd integer of the separation lemma, (b)). -/
theorem tubes_cross03 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F0) (hqF : q.F = Fam.F3) (y : H)
    (hp : rPlane L2 L3 LT p y < LT / 4) (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  obtain ⟨p4, p5, p6⟩ := tube_F0 hT h2 h3 p hpF y hp
  obtain ⟨q2, q3, q6⟩ := tube_F3 hT h2 h3 q hqF y hq
  have key : (y.y6 - q.c + q.a * (1 - y.y5) + q.b * (1 - y.y4) - 1 - y.y4 - y.y5) -
      (y.y6 - p.c - y.y2 * (y.y5 - p.b) - y.y3 * (y.y4 - p.a)) =
      ((p.c - q.c + q.a + q.b - q.a * p.b - q.b * p.a - 1 - p.a - p.b : ℤ) : ℝ) +
      ((y.y2 - 1 - q.a) * (y.y5 - p.b) + (y.y3 - 1 - q.b) * (y.y4 - p.a)) := by
    push_cast; ring
  have r1 : |(y.y2 - 1 - q.a) * (y.y5 - p.b)| < 1 / 256 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y.y2 - 1 - (q.a : ℝ)), abs_nonneg (y.y5 - (p.b : ℝ))]
  have r2 : |(y.y3 - 1 - q.b) * (y.y4 - p.a)| < 1 / 256 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y.y3 - 1 - (q.b : ℝ)), abs_nonneg (y.y4 - (p.a : ℝ))]
  have hN : (p.c - q.c + q.a + q.b - q.a * p.b - q.b * p.a - 1 - p.a - p.b : ℤ) = 0 := by
    apply int_eq_of_abs_lt_one (n := 0)
    rw [abs_lt] at p6 q6 r1 r2 ⊢
    push_cast
    constructor <;> nlinarith [p6.1, p6.2, q6.1, q6.2, r1.1, r1.2, r2.1, r2.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *
  rcases this with ⟨hqa, hqb, hqc⟩
  obtain ⟨hpa, hpb, hpc⟩ := ‹p.a % 2 = 0 ∧ p.b % 2 = 0 ∧ p.c % 2 = 0›
  have e1 : (2 : ℤ) ∣ q.a * p.b := Dvd.dvd.mul_right (by omega) _
  have e2 : (2 : ℤ) ∣ q.b * p.a := Dvd.dvd.mul_left (by omega) _
  omega

/-- Tubes of a `σθ₁`-plane and a `σθ₂`-plane are disjoint (the odd integer of the separation lemma, (b), partner families). -/
theorem tubes_cross12 {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F1) (hqF : q.F = Fam.F2) (y : H)
    (hp : rPlane L2 L3 LT p y < LT / 4) (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  obtain ⟨p2, p5, p6⟩ := tube_F1 hT h2 h3 p hpF y hp
  obtain ⟨q4, q3, q6⟩ := tube_F2 hT h2 h3 q hqF y hq
  have key : (y.y1 - p.c + y.y4 * (1 - y.y5 - p.b) + p.a - p.a * y.y3) -
      (y.y1 - y.y3 - q.c - (y.y2 - 1) * (y.y3 - q.b) - y.y5 - q.a * y.y5) =
      ((q.c - p.c + p.a + q.b - p.a * q.b + 1 - p.b + q.a - q.a * p.b : ℤ) : ℝ) +
      ((y.y4 - 1 - q.a) * (1 - y.y5 - p.b) + (y.y2 - p.a) * (y.y3 - q.b)) := by
    push_cast; ring
  have r1 : |(y.y4 - 1 - q.a) * (1 - y.y5 - p.b)| < 1 / 256 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y.y4 - 1 - (q.a : ℝ)), abs_nonneg (1 - y.y5 - (p.b : ℝ))]
  have r2 : |(y.y2 - p.a) * (y.y3 - q.b)| < 1 / 256 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y.y2 - (p.a : ℝ)), abs_nonneg (y.y3 - (q.b : ℝ))]
  have hN : (q.c - p.c + p.a + q.b - p.a * q.b + 1 - p.b + q.a - q.a * p.b : ℤ) = 0 := by
    apply int_eq_of_abs_lt_one (n := 0)
    rw [abs_lt] at p6 q6 r1 r2 ⊢
    push_cast
    constructor <;> nlinarith [p6.1, p6.2, q6.1, q6.2, r1.1, r1.2, r2.1, r2.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *
  rcases this with ⟨hqa, hqb, hqc⟩
  obtain ⟨hpa, hpb, hpc⟩ := ‹p.a % 2 = 0 ∧ p.b % 2 = 0 ∧ p.c % 2 = 0›
  have e1 : (2 : ℤ) ∣ p.a * q.b := Dvd.dvd.mul_right (by omega) _
  have e2 : (2 : ℤ) ∣ q.a * p.b := Dvd.dvd.mul_left (by omega) _
  omega

/-- **Lemma (C9).** **Disjointness of the tubes** (coordinate version of
the separation lemma for the planes): if `4 L_T ≤ L₂`, `4 L_T ≤ L₃`, a point cannot lie in the tubes
`{r_P < L_T/4}` of two different planes.

Proof plan (with coordinates instead of curves): reduce by
`rPlane_Pihat`-type transport to `p = (F0,a,b,c)` or to the pair of partner families. Write the
three tube conditions as `|L₂(y⁴−a)| < L_T/4`, `|L₃(y⁵−b)| < L_T/4`,
`|L_T(y⁶ − c − y²(y⁵−b) − y³(y⁴−a))| < L_T/4` (and the transported ones, `Phi3_apply`,
`Phi1_apply`, `Phi2_apply`, `Phi3inv` …). Different base labels: two even integers at distance
`< 1/8` coincide. Same base labels: the third coordinates differ by `|c − c'| ≥ 2 > 1/2`. Partner
families `σ`/`σθ₃` (`sep_b_odd` in `Nil/Separation.lean`): the third coordinates differ by an odd
integer up to products of two quantities of size `≤ 1/16` (here `4L_T ≤ L₂, L₃` is used). Other
pairs: a base coordinate is even for one and odd for the other (`sep_c_base`). Alternatively: the
curve `t ↦ g·n·s(tx)` has length `≤ r_P`, so the metric statement of the separation lemma applies. -/
theorem tubes_disjoint {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpq : p ≠ q) (y : H) (hp : rPlane L2 L3 LT p y < LT / 4)
    (hq : rPlane L2 L3 LT q y < LT / 4) : False := by
  by_cases hF : p.F = q.F
  · exact tubes_same_family hT h2 h3 hF hpq y hp hq
  rcases hFp : p.F with _ | _ | _ | _ <;> rcases hFq : q.F with _ | _ | _ | _ <;>
    rw [hFp, hFq] at hF <;> first
    | exact absurd rfl hF
    | exact tubes_cross01 hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross01 hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross02 hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross02 hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross03 hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross03 hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross12 hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross12 hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross13 hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross13 hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross23 hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross23 hT h2 h3 hFq hFp y hq hp

/-- Coordinates of an element `π = L_γ Q_k` of `Π̂`: on `y²,…,y⁶` it acts as `δ ∘ (sign map)`
with `δ = (·,d₂,d₃,d₄,d₅,d₆)` even integers, signs `e₂,…,e₆ = ±1`, `e₆ = e₂e₅ = e₃e₄`. -/
theorem Aset_coords {π : Equiv.Perm H} (hπ : π ∈ Aset) :
    ∃ d2 d3 d4 d5 d6 e2 e3 e4 e5 e6 : ℤ,
      d2 % 2 = 0 ∧ d3 % 2 = 0 ∧ d4 % 2 = 0 ∧ d5 % 2 = 0 ∧ d6 % 2 = 0 ∧
      (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧ (e4 = 1 ∨ e4 = -1) ∧ (e5 = 1 ∨ e5 = -1) ∧
      (e6 = 1 ∨ e6 = -1) ∧ e6 = e2 * e5 ∧ e6 = e3 * e4 ∧
      ∀ z : H, (π z).y2 = d2 + e2 * z.y2 ∧ (π z).y3 = d3 + e3 * z.y3 ∧
        (π z).y4 = d4 + e4 * z.y4 ∧ (π z).y5 = d5 + e5 * z.y5 ∧
        (π z).y6 = d6 + e6 * z.y6 + d2 * (e5 * z.y5) + d3 * (e4 * z.y4) := by
  obtain ⟨γ, hγ, k, rfl⟩ := hπ
  obtain ⟨u, v, m, n, p, r, rfl, -, -, -⟩ := hγ
  cases k
  · refine ⟨2 * m + (0), 2 * p + (0), 2 * n, 2 * r, 2 * v, 1, 1, 1, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring
  · refine ⟨2 * m + (0), 2 * p + (2), 2 * n, 2 * r, 2 * v, -1, 1, -1, 1, -1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring
  · refine ⟨2 * m + (2), 2 * p + (0), 2 * n, 2 * r, 2 * v, 1, -1, 1, -1, -1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring
  · refine ⟨2 * m + (-2), 2 * p + (2), 2 * n, 2 * r, 2 * v, -1, -1, -1, -1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring
  · refine ⟨2 * m + (0), 2 * p + (0), 2 * n, 2 * r, 2 * v, 1, 1, -1, -1, -1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring
  · refine ⟨2 * m + (0), 2 * p + (2), 2 * n, 2 * r, 2 * v, -1, 1, 1, -1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring
  · refine ⟨2 * m + (2), 2 * p + (0), 2 * n, 2 * r, 2 * v, 1, -1, -1, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring
  · refine ⟨2 * m + (-2), 2 * p + (2), 2 * n, 2 * r, 2 * v, -1, -1, 1, 1, -1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun z => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Q, sv, gA, gam, sv1, sv2, sv3] <;> push_cast <;> ring

/-- Core of `rPlane_Pihat` for the family `σ`: an element of `Π̂` maps the three transverse
quantities of the plane `(a,b,c)` to those of a plane `(a',b',c')`, up to signs. -/
theorem Pihat_core {π : Equiv.Perm H} (hπ : π ∈ Pihat) {a b c : ℤ} (ha : a % 2 = 0)
    (hb : b % 2 = 0) (hc : c % 2 = 0) :
    ∃ a' b' c' : ℤ, a' % 2 = 0 ∧ b' % 2 = 0 ∧ c' % 2 = 0 ∧ ∀ z : H,
      ((π z).y4 - a' = (z.y4 - a) ∨ (π z).y4 - a' = -(z.y4 - a)) ∧
      ((π z).y5 - b' = (z.y5 - b) ∨ (π z).y5 - b' = -(z.y5 - b)) ∧
      ((π z).y6 - c' - (π z).y2 * ((π z).y5 - b') - (π z).y3 * ((π z).y4 - a') =
          (z.y6 - c - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a)) ∨
       (π z).y6 - c' - (π z).y2 * ((π z).y5 - b') - (π z).y3 * ((π z).y4 - a') =
          -(z.y6 - c - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a))) := by
  obtain ⟨d2, d3, d4, d5, d6, e2, e3, e4, e5, e6, hd2, hd3, hd4, hd5, hd6, he2, he3, he4, he5, he6,
    h25, h34, hz⟩ := Aset_coords (Pihat_subset_Aset hπ)
  refine ⟨d4 + e4 * a, d5 + e5 * b, d6 + d2 * e5 * b + d3 * e4 * a + e6 * c, ?_, ?_, ?_, fun z => ?_⟩
  · rcases he4 with rfl | rfl <;> omega
  · rcases he5 with rfl | rfl <;> omega
  · have h1 : (2 : ℤ) ∣ d2 * e5 * b := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by omega) _) _
    have h2 : (2 : ℤ) ∣ d3 * e4 * a := Dvd.dvd.mul_right (Dvd.dvd.mul_right (by omega) _) _
    have h3 : (2 : ℤ) ∣ e6 * c := Dvd.dvd.mul_left (by omega) _
    omega
  · obtain ⟨z2, z3, z4, z5, z6⟩ := hz z
    have h25' : (e6 : ℝ) = e2 * e5 := by exact_mod_cast h25
    have h34' : (e6 : ℝ) = e3 * e4 := by exact_mod_cast h34
    have E4 : (π z).y4 - ((d4 + e4 * a : ℤ) : ℝ) = e4 * (z.y4 - a) := by rw [z4]; push_cast; ring
    have E5 : (π z).y5 - ((d5 + e5 * b : ℤ) : ℝ) = e5 * (z.y5 - b) := by rw [z5]; push_cast; ring
    have E6 : (π z).y6 - ((d6 + d2 * e5 * b + d3 * e4 * a + e6 * c : ℤ) : ℝ) -
        (π z).y2 * ((π z).y5 - ((d5 + e5 * b : ℤ) : ℝ)) -
        (π z).y3 * ((π z).y4 - ((d4 + e4 * a : ℤ) : ℝ)) =
        e6 * (z.y6 - c - z.y2 * (z.y5 - b) - z.y3 * (z.y4 - a)) := by
      rw [E5, E4, z6, z2, z3]; push_cast
      linear_combination (z.y2 * (z.y5 - b)) * h25' + (z.y3 * (z.y4 - a)) * h34'
    refine ⟨?_, ?_, ?_⟩
    · rw [E4]; rcases he4 with rfl | rfl <;> simp
    · rw [E5]; rcases he5 with rfl | rfl <;> simp
    · rw [E6]; rcases he6 with rfl | rfl <;> simp

/-- `Φ_F⁻¹ π Φ_F ∈ Π̂` for `π ∈ Π̂` (affine transport lemma: `Φ_F` normalises `Π̂`). -/
theorem Phi_conj_mem {π : Equiv.Perm H} (hπ : π ∈ Pihat) (F : Fam) :
    (Phi F)⁻¹ * π * Phi F ∈ Pihat := by
  cases F
  · simpa [Phi] using hπ
  · exact (Phi3_normalises.2.2 π hπ).2
  · exact (Phi1_normalises.2.2 π hπ).2
  · exact (Phi2_normalises.2.2 π hπ).2

/-- **Lemma (C7).** `Π̂` permutes the planes together with their transverse radii: for
`π ∈ Π̂` and a plane `p` there is a plane `p'` (the image `π(p)`) with `r_{p'}(π y) = r_p(y)` for
all `y` (`h_F` is invariant under `Π̂`: it is defined from the set of planes
of `F` and the metric).

Proof plan: for `F = F0` and `π = L δ ∘ g` (`Pihat_subset_Aset`): with `y = g_P·n·s(x)` (product
chart, `prodChart_eq_mul`), `π y = (δ g(g_P)) g(n) s(g x)` because `g` is a sign automorphism with
`g(0,0,0,x) = (0,0,0,±x)`; `δ g(g_P) = g_{P'} m` with `m ∈ N_σ` (the image plane is a coset,
`lem_planes_b`); so `X_{P'}(π y) = (±L₂x⁴, ±L₃x⁵, ±L_Tx⁶)` and the norms agree. For general `F`
conjugate by `Φ_F` (`Phi*_theta*`, `Phi*_sigma` in `Nil/Transport2.lean`: `Φ_F` normalises `Π̂`);
the composite `Φ_{F'}⁻¹ π Φ_F` maps family `σ` to family `σ` and preserves the pairs of
directions `{2,4}, {3,5}, {1,6}`, so it acts on `(x⁴,x⁵,x⁶)` by signs. -/
theorem rPlane_Pihat {L2 L3 LT : ℝ} {π : Equiv.Perm H} (hπ : π ∈ Pihat) (p : PlaneIdx) :
    ∃ p' : PlaneIdx, ∀ y, rPlane L2 L3 LT p' ((π : H → H) y) = rPlane L2 L3 LT p y := by
  obtain ⟨ha, hb, hc⟩ := p.par
  obtain ⟨a', b', c', ha', hb', hc', hcore⟩ := Pihat_core (Phi_conj_mem hπ p.F) ha hb hc
  refine ⟨⟨p.F, a', b', c', ⟨ha', hb', hc'⟩⟩, fun y => ?_⟩
  have hw : (Phi p.F)⁻¹ (π y) = ((Phi p.F)⁻¹ * π * Phi p.F) ((Phi p.F)⁻¹ y) := by
    simp [Equiv.Perm.mul_apply]
  unfold rPlane
  congr 1
  rw [Xpl_fst, Xpl_snd, Xpl_thd, Xpl_fst, Xpl_snd, Xpl_thd]
  simp only []
  rw [hw]
  obtain ⟨h4, h5, h6⟩ := hcore ((Phi p.F)⁻¹ y)
  set z := (Phi p.F)⁻¹ y
  set w := ((Phi p.F)⁻¹ * π * Phi p.F) z
  have e4 : (L2 * w.y4 - L2 * (a' : ℝ)) ^ 2 = (L2 * z.y4 - L2 * (p.a : ℝ)) ^ 2 := by
    calc _ = (L2 * (w.y4 - a')) ^ 2 := by ring
      _ = (L2 * (z.y4 - p.a)) ^ 2 := by rcases h4 with h | h <;> rw [h] <;> ring
      _ = _ := by ring
  have e5 : (L3 * w.y5 - L3 * (b' : ℝ)) ^ 2 = (L3 * z.y5 - L3 * (p.b : ℝ)) ^ 2 := by
    calc _ = (L3 * (w.y5 - b')) ^ 2 := by ring
      _ = (L3 * (z.y5 - p.b)) ^ 2 := by rcases h5 with h | h <;> rw [h] <;> ring
      _ = _ := by ring
  have e6 : (LT * (w.y6 - c' - w.y2 * (w.y5 - b') - w.y3 * (w.y4 - a'))) ^ 2 =
      (LT * (z.y6 - p.c - z.y2 * (z.y5 - p.b) - z.y3 * (z.y4 - p.a))) ^ 2 := by
    rcases h6 with h | h <;> rw [h] <;> ring
  rw [e4, e5, e6]

/-- The coordinates `y², …, y⁶` of `Φ_F⁻¹ y` are continuous in `y`. -/
theorem continuous_zcoords (F : Fam) :
    Continuous (fun y : H => ((Phi F)⁻¹ y).y2) ∧ Continuous (fun y : H => ((Phi F)⁻¹ y).y3) ∧
    Continuous (fun y : H => ((Phi F)⁻¹ y).y4) ∧ Continuous (fun y : H => ((Phi F)⁻¹ y).y5) ∧
    Continuous (fun y : H => ((Phi F)⁻¹ y).y6) := by
  have c1 := continuous_y1
  have c2 := continuous_y2
  have c3 := continuous_y3
  have c4 := continuous_y4
  have c5 := continuous_y5
  have c6 := continuous_y6
  cases F
  · simp only [Phi_inv_F0]; exact ⟨c2, c3, c4, c5, c6⟩
  · simp only [Phi_inv_F3, Phi3inv]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop
  · simp only [Phi_inv_F1, Phi1inv]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop
  · simp only [Phi_inv_F2, Phi2inv]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- Each `r_P` is continuous on `H`. -/
theorem continuous_rPlane (L2 L3 LT : ℝ) (p : PlaneIdx) : Continuous (rPlane L2 L3 LT p) := by
  obtain ⟨c2, c3, c4, c5, c6⟩ := continuous_zcoords p.F
  have : rPlane L2 L3 LT p = fun y => Real.sqrt ((L2 * ((Phi p.F)⁻¹ y).y4 - L2 * p.a) ^ 2 +
      (L3 * ((Phi p.F)⁻¹ y).y5 - L3 * p.b) ^ 2 + (LT * (((Phi p.F)⁻¹ y).y6 - p.c -
        ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a))) ^ 2) := by
    funext y; rw [rPlane, Xpl_fst, Xpl_snd, Xpl_thd]
  rw [this]
  exact Real.continuous_sqrt.comp (by fun_prop)

/-- Only finitely many integers have absolute value at most `K`. -/
theorem finite_int_abs_le (K : ℝ) : {m : ℤ | |(m : ℝ)| ≤ K}.Finite := by
  refine (Set.finite_Icc (-⌈K⌉) ⌈K⌉).subset fun m hm => ?_
  have h := abs_le.mp (show |(m : ℝ)| ≤ K from hm)
  have h1 : (m : ℝ) ≤ ⌈K⌉ := h.2.trans (Int.le_ceil K)
  have h2 : -(⌈K⌉ : ℝ) ≤ m := by linarith [Int.le_ceil K, h.1]
  constructor
  · have : ((-⌈K⌉ : ℤ) : ℝ) ≤ m := by push_cast; exact h2
    exact_mod_cast this
  · exact_mod_cast h1

/-- Each of three reals is bounded by the Euclidean norm. -/
theorem abs_le_sqrt3 (A B C : ℝ) :
    |A| ≤ Real.sqrt (A ^ 2 + B ^ 2 + C ^ 2) ∧ |B| ≤ Real.sqrt (A ^ 2 + B ^ 2 + C ^ 2) ∧
    |C| ≤ Real.sqrt (A ^ 2 + B ^ 2 + C ^ 2) :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg B, sq_nonneg C]),
   Real.abs_le_sqrt (by nlinarith [sq_nonneg A, sq_nonneg C]),
   Real.abs_le_sqrt (by nlinarith [sq_nonneg A, sq_nonneg B])⟩

/-- If `r_P(y) ≤ C` then the three transverse quantities (in the coordinates `z = Φ_F⁻¹ y`) are at most `C` in absolute value. -/
theorem abs_le_of_rPlane {L2 L3 LT : ℝ} (p : PlaneIdx) (y : H) {C : ℝ}
    (h : rPlane L2 L3 LT p y ≤ C) :
    |L2 * (((Phi p.F)⁻¹ y).y4 - p.a)| ≤ C ∧ |L3 * (((Phi p.F)⁻¹ y).y5 - p.b)| ≤ C ∧
    |LT * (((Phi p.F)⁻¹ y).y6 - p.c - ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a))| ≤ C := by
  obtain ⟨h1, h2, h3⟩ := abs_le_sqrt3 (Xpl L2 L3 LT p y).1 (Xpl L2 L3 LT p y).2.1 (Xpl L2 L3 LT p y).2.2
  rw [← rPlane] at h1 h2 h3
  rw [Xpl_fst] at h1
  rw [Xpl_snd] at h2
  rw [Xpl_thd] at h3
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (h1.trans h)
    congr 1; ring
  · refine le_trans (le_of_eq ?_) (h2.trans h)
    congr 1; ring
  · exact h3.trans h

/-- `|L (x - a)| ≤ C` gives `|x - a| ≤ C / L` for `L > 0`. -/
theorem abs_sub_le_div {L x a C : ℝ} (hL : 0 < L) (h : |L * (x - a)| ≤ C) : |x - a| ≤ C / L := by
  rw [abs_mul, abs_of_pos hL] at h
  rw [le_div_iff₀ hL]; linarith

/-- Local finiteness (one family): only finitely many planes of a given family come within `C` of a point of the box `[-B,B]⁶` (labels are bounded, by compactness of the box). -/
theorem finite_planes_fam {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) (F : Fam)
    (B C : ℝ) :
    {p : PlaneIdx | p.F = F ∧ ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C}.Finite := by
  obtain ⟨c2, c3, c4, c5, c6⟩ := continuous_zcoords F
  obtain ⟨K2, hK2⟩ := (isCompact_box B).exists_bound_of_continuousOn c2.continuousOn
  obtain ⟨K3, hK3⟩ := (isCompact_box B).exists_bound_of_continuousOn c3.continuousOn
  obtain ⟨K4, hK4⟩ := (isCompact_box B).exists_bound_of_continuousOn c4.continuousOn
  obtain ⟨K5, hK5⟩ := (isCompact_box B).exists_bound_of_continuousOn c5.continuousOn
  obtain ⟨K6, hK6⟩ := (isCompact_box B).exists_bound_of_continuousOn c6.continuousOn
  let f : PlaneIdx → ℤ × ℤ × ℤ := fun p => (p.a, p.b, p.c)
  have hinj : Set.InjOn f {p : PlaneIdx | p.F = F ∧ ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C} := by
    rintro ⟨F1, a1, b1, c1, hp1⟩ ⟨hF1, -⟩ ⟨F2, a2, b2, c2', hp2⟩ ⟨hF2, -⟩ hf
    simp only [f, Prod.mk.injEq] at hf hF1 hF2
    obtain ⟨rfl, rfl, rfl⟩ := hf
    subst hF1 hF2
    rfl
  refine Set.Finite.of_finite_image ?_ hinj
  refine ((finite_int_abs_le (K4 + C / L2)).prod ((finite_int_abs_le (K5 + C / L3)).prod
    (finite_int_abs_le (K6 + K2 * (C / L3) + K3 * (C / L2) + C / LT)))).subset ?_
  rintro _ ⟨p, ⟨hF, y, hy, hr⟩, rfl⟩
  obtain ⟨e4, e5, e6⟩ := abs_le_of_rPlane p y hr
  rw [hF] at e4 e5 e6
  have d4 := abs_sub_le_div h2 e4
  have d5 := abs_sub_le_div h3 e5
  have d6 : |((Phi F)⁻¹ y).y6 - p.c - ((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)
       - ((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a)| ≤ C / LT := by
    rw [abs_mul, abs_of_pos hT] at e6
    rw [le_div_iff₀ hT]; linarith
  have k2 := hK2 y hy
  have k3 := hK3 y hy
  have k4 := hK4 y hy
  have k5 := hK5 y hy
  have k6 := hK6 y hy
  rw [Real.norm_eq_abs] at k2 k3 k4 k5 k6
  refine ⟨?_, ?_, ?_⟩
  · show |(p.a : ℝ)| ≤ K4 + C / L2
    calc |(p.a : ℝ)| = |((Phi F)⁻¹ y).y4 - (((Phi F)⁻¹ y).y4 - p.a)| := by ring_nf
      _ ≤ |((Phi F)⁻¹ y).y4| + |((Phi F)⁻¹ y).y4 - p.a| := abs_sub _ _
      _ ≤ _ := add_le_add k4 d4
  · show |(p.b : ℝ)| ≤ K5 + C / L3
    calc |(p.b : ℝ)| = |((Phi F)⁻¹ y).y5 - (((Phi F)⁻¹ y).y5 - p.b)| := by ring_nf
      _ ≤ |((Phi F)⁻¹ y).y5| + |((Phi F)⁻¹ y).y5 - p.b| := abs_sub _ _
      _ ≤ _ := add_le_add k5 d5
  · show |(p.c : ℝ)| ≤ K6 + K2 * (C / L3) + K3 * (C / L2) + C / LT
    have m1 : |((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)| ≤ K2 * (C / L3) := by
      rw [abs_mul]; exact mul_le_mul k2 d5 (abs_nonneg _) ((abs_nonneg _).trans k2)
    have m2 : |((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a)| ≤ K3 * (C / L2) := by
      rw [abs_mul]; exact mul_le_mul k3 d4 (abs_nonneg _) ((abs_nonneg _).trans k3)
    have hc : (p.c : ℝ) = ((Phi F)⁻¹ y).y6 - ((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)
       - ((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a) - (((Phi F)⁻¹ y).y6 - p.c - ((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)
       - ((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a)) := by ring
    rw [hc]
    calc _ ≤ |((Phi F)⁻¹ y).y6 - ((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)
       - ((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a)| + |((Phi F)⁻¹ y).y6 - p.c - ((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)
       - ((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a)| := abs_sub _ _
      _ ≤ (|((Phi F)⁻¹ y).y6| + |((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)| +
           |((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a)|) + C / LT := by
        gcongr
        calc _ ≤ |((Phi F)⁻¹ y).y6 - ((Phi F)⁻¹ y).y2 * (((Phi F)⁻¹ y).y5 - p.b)| +
              |((Phi F)⁻¹ y).y3 * (((Phi F)⁻¹ y).y4 - p.a)| := abs_sub _ _
          _ ≤ _ := by gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith

/-- Local finiteness: only finitely many planes come within `C` of a point of the box `[-B,B]⁶`. -/
theorem finite_planes_near {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) (B C : ℝ) :
    {p : PlaneIdx | ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C}.Finite := by
  have hu : {p : PlaneIdx | ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C} ⊆
      {p | p.F = Fam.F0 ∧ ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C} ∪
      {p | p.F = Fam.F3 ∧ ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C} ∪
      {p | p.F = Fam.F1 ∧ ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C} ∪
      {p | p.F = Fam.F2 ∧ ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C} := by
    intro p hp
    rcases hF : p.F with _ | _ | _ | _
    · exact Or.inl (Or.inl (Or.inl ⟨hF, hp⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hF, hp⟩))
    · exact Or.inl (Or.inr ⟨hF, hp⟩)
    · exact Or.inr ⟨hF, hp⟩
  exact (((finite_planes_fam h2 h3 hT _ B C).union (finite_planes_fam h2 h3 hT _ B C)).union
    (finite_planes_fam h2 h3 hT _ B C)).union (finite_planes_fam h2 h3 hT _ B C) |>.subset hu

/-- A point lies in the box whose size is the sum of its absolute coordinates. -/
theorem mem_box_sum (y : H) : y ∈ box (|y.y1| + |y.y2| + |y.y3| + |y.y4| + |y.y5| + |y.y6|) := by
  have := abs_nonneg y.y1; have := abs_nonneg y.y2; have := abs_nonneg y.y3
  have := abs_nonneg y.y4; have := abs_nonneg y.y5; have := abs_nonneg y.y6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith


/-- **Lemma (C7).** For positive lengths `r = min_P r_P` is continuous on `H`.

Proof plan: each `r_P` is continuous (polynomial coordinates, `continuous_induced_dom`,
`Real.continuous_sqrt`). Locally finite infimum: near `y₀` all but finitely many `r_P` exceed
`r(y₀) + 1` (labels of planes with `r_P ≤ C` near `y₀` are bounded, as in `isClosed_planeSet`), so
locally `r` is a finite minimum (`Finset.inf'`, `Continuous.min`). -/
theorem continuous_rmin {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) :
    Continuous (rmin L2 L3 LT) := by
  classical
  rw [continuous_iff_continuousAt]
  intro y0
  set B : ℝ := |y0.y1| + |y0.y2| + |y0.y3| + |y0.y4| + |y0.y5| + |y0.y6| + 1 with hB
  obtain ⟨p0⟩ : Nonempty PlaneIdx := inferInstance
  set C : ℝ := rPlane L2 L3 LT p0 y0 + 1 with hC
  let V : Set H := {y | |y.y1| < B} ∩ ({y | |y.y2| < B} ∩ ({y | |y.y3| < B} ∩ ({y | |y.y4| < B} ∩ ({y | |y.y5| < B} ∩ {y | |y.y6| < B}))))
  have hVo : IsOpen V := by
    refine (isOpen_lt continuous_y1.abs continuous_const).inter ?_
    refine (isOpen_lt continuous_y2.abs continuous_const).inter ?_
    refine (isOpen_lt continuous_y3.abs continuous_const).inter ?_
    refine (isOpen_lt continuous_y4.abs continuous_const).inter ?_
    refine (isOpen_lt continuous_y5.abs continuous_const).inter ?_
    exact isOpen_lt continuous_y6.abs continuous_const
  have hy0V : y0 ∈ V := by
    have := abs_nonneg y0.y1; have := abs_nonneg y0.y2; have := abs_nonneg y0.y3
    have := abs_nonneg y0.y4; have := abs_nonneg y0.y5; have := abs_nonneg y0.y6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Set.mem_setOf_eq] <;> linarith
  have hWo : IsOpen {y : H | rPlane L2 L3 LT p0 y < C} :=
    isOpen_lt (continuous_rPlane L2 L3 LT p0) continuous_const
  have hy0W : y0 ∈ {y : H | rPlane L2 L3 LT p0 y < C} := by
    show rPlane L2 L3 LT p0 y0 < C; linarith
  have hfin := finite_planes_near h2 h3 hT B C
  set T : Finset PlaneIdx := hfin.toFinset ∪ {p0} with hTdef
  have hTne : T.Nonempty := ⟨p0, by simp [hTdef]⟩
  have hg : ContinuousAt (fun y => T.inf' hTne fun p => rPlane L2 L3 LT p y) y0 :=
    ContinuousAt.finset_inf'_apply hTne fun p _ => (continuous_rPlane L2 L3 LT p).continuousAt
  refine hg.congr ?_
  filter_upwards [hVo.mem_nhds hy0V, hWo.mem_nhds hy0W] with y hyV hyW
  have hybox : y ∈ box B := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hyV
    exact ⟨le_of_lt a1, le_of_lt a2, le_of_lt a3, le_of_lt a4, le_of_lt a5, le_of_lt a6⟩
  apply le_antisymm
  · refine le_ciInf fun p => ?_
    by_cases hpT : p ∈ T
    · exact Finset.inf'_le _ hpT
    · have hpS : p ∉ {p : PlaneIdx | ∃ y ∈ box B, rPlane L2 L3 LT p y ≤ C} := by
        intro hp
        exact hpT (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hp))
      have h1 : C < rPlane L2 L3 LT p y := by
        by_contra hnot
        exact hpS ⟨y, hybox, not_lt.mp hnot⟩
      have h0 : T.inf' hTne (fun p => rPlane L2 L3 LT p y) ≤ rPlane L2 L3 LT p0 y :=
        Finset.inf'_le _ (by simp [hTdef])
      have hyW' : rPlane L2 L3 LT p0 y < C := hyW
      linarith
  · obtain ⟨p', hp', hpe⟩ := Finset.exists_mem_eq_inf' hTne fun p => rPlane L2 L3 LT p y
    rw [hpe]
    exact rmin_le_rPlane L2 L3 LT p' y

/-- **Lemma (C4).** `r > 0` exactly on `H°` (the infimum is attained, by local finiteness).

Proof plan: `←` direction: `rmin_le_rPlane`, `rPlane_eq_zero_iff`, `planeSet_eq_iUnion`.
`→` direction: if `y ∈ H°` then near `y` only finitely many planes have `r_P ≤ 1`; each has
`r_P(y) > 0` (`rPlane_eq_zero_iff`); take the minimum. -/
theorem rmin_pos_iff {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) (y : H) :
    0 < rmin L2 L3 LT y ↔ y ∈ Hcirc := by
  constructor
  · intro hpos
    by_contra hy
    have hy' : y ∈ planeSet := by simpa [Hcirc] using hy
    rw [planeSet_eq_iUnion, Set.mem_iUnion] at hy'
    obtain ⟨p, hp⟩ := hy'
    have h0 := (rPlane_eq_zero_iff h2 h3 hT p y).mpr hp
    have := rmin_le_rPlane L2 L3 LT p y
    linarith
  · intro hy
    have hpos : ∀ p : PlaneIdx, 0 < rPlane L2 L3 LT p y := by
      intro p
      rcases (rPlane_nonneg L2 L3 LT p y).lt_or_eq with h | h
      · exact h
      · exfalso
        have hp := (rPlane_eq_zero_iff h2 h3 hT p y).mp h.symm
        apply hy
        rw [planeSet_eq_iUnion, Set.mem_iUnion]
        exact ⟨p, hp⟩
    have hfin := finite_planes_near h2 h3 hT
      (|y.y1| + |y.y2| + |y.y3| + |y.y4| + |y.y5| + |y.y6|) 1
    set S : Set PlaneIdx := {p | rPlane L2 L3 LT p y ≤ 1} with hS
    have hSfin : S.Finite := hfin.subset fun p hp => ⟨y, mem_box_sum y, hp⟩
    by_cases hne : S.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := Set.exists_min_image S (fun p => rPlane L2 L3 LT p y) hSfin hne
      have hδ : 0 < min 1 (rPlane L2 L3 LT p0 y) := lt_min one_pos (hpos p0)
      refine lt_of_lt_of_le hδ (le_ciInf fun p => ?_)
      by_cases hp : rPlane L2 L3 LT p y ≤ 1
      · exact (min_le_right _ _).trans (hmin p hp)
      · exact (min_le_left _ _).trans (not_le.mp hp).le
    · refine lt_of_lt_of_le one_pos (le_ciInf fun p => ?_)
      by_contra hlt
      exact hne ⟨p, (not_le.mp hlt).le⟩

/-- `r` is invariant under `Π̂` (consequence of `rPlane_Pihat`). -/
theorem rmin_Pihat {L2 L3 LT : ℝ} {π : Equiv.Perm H} (hπ : π ∈ Pihat) (y : H) :
    rmin L2 L3 LT ((π : H → H) y) = rmin L2 L3 LT y := by
  have key : ∀ {σ : Equiv.Perm H}, σ ∈ Pihat → ∀ z, rmin L2 L3 LT ((σ : H → H) z) ≤
      rmin L2 L3 LT z := by
    intro σ hσ z
    refine le_ciInf fun p => ?_
    obtain ⟨p', hp'⟩ := rPlane_Pihat (L2 := L2) (L3 := L3) (LT := LT) hσ p
    rw [← hp' z]
    exact rmin_le_rPlane L2 L3 LT p' _
  refine le_antisymm (key hπ y) ?_
  have := key (inv_mem hπ) ((π : H → H) y)
  simpa using this

end EinsteinSmallDiameter.Construction
