import EinsteinSmallDiameter.Construction.Tubes

/-!
# Wide tubes

Copies of the tube-disjointness lemmas of `Construction/Tubes.lean` with the tube radius `3 L_T / 8` instead of `L_T / 4`
(coordinate bounds `3/32`, `3/8`). Needed because `r₁` may equal `L_T/4`, and a smooth cut-off of the singular part of `F`
near a plane needs a slightly larger tube free of other planes (`curvF_productMonopole`).
-/

namespace EinsteinSmallDiameter.Construction
open EinsteinSmallDiameter.Nil

/-- Two integers within `1/4` of the same real number coincide. -/
theorem int_eq_of_closeW (x : ℝ) (m n : ℤ) (h1 : |x - m| < 3 / 32) (h2 : |x - n| < 3 / 32) :
    m = n := by
  by_contra hne
  have h3 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have h4 : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast h3
  have h5 : |(m : ℝ) - n| ≤ |x - m| + |x - n| := by
    calc |(m : ℝ) - n| = |(x - n) - (x - m)| := by ring_nf
      _ ≤ |x - n| + |x - m| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

/-- The three tube conditions in the coordinates `z = Φ_F⁻¹ y`. -/
theorem tube_boundsW {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (y : H) (hp : rPlane L2 L3 LT p y < 3 * LT / 8) :
    |((Phi p.F)⁻¹ y).y4 - p.a| < 3 / 32 ∧ |((Phi p.F)⁻¹ y).y5 - p.b| < 3 / 32 ∧
    |((Phi p.F)⁻¹ y).y6 - p.c - ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a)| < 3 / 8 := by
  have hL2 : 0 < L2 := by linarith
  have hL3 : 0 < L3 := by linarith
  rw [rPlane, Real.sqrt_lt' (by linarith)] at hp
  rw [Xpl_fst, Xpl_snd, Xpl_thd] at hp
  set A := L2 * ((Phi p.F)⁻¹ y).y4 - L2 * p.a with hA
  set B := L3 * ((Phi p.F)⁻¹ y).y5 - L3 * p.b with hB
  set C := LT * (((Phi p.F)⁻¹ y).y6 - p.c - ((Phi p.F)⁻¹ y).y2 * (((Phi p.F)⁻¹ y).y5 - p.b)
       - ((Phi p.F)⁻¹ y).y3 * (((Phi p.F)⁻¹ y).y4 - p.a)) with hC
  have hA' : |A| < 3 * LT / 8 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg B, sq_nonneg C]) (by linarith)
  have hB' : |B| < 3 * LT / 8 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg A, sq_nonneg C]) (by linarith)
  have hC' : |C| < 3 * LT / 8 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg A, sq_nonneg B]) (by linarith)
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

/-- Tube condition of a plane of the family `σ`, in the coordinates of `y`. -/
theorem tube_F0W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F0) (y : H) (hp : rPlane L2 L3 LT p y < 3 * LT / 8) :
    |y.y4 - p.a| < 3 / 32 ∧ |y.y5 - p.b| < 3 / 32 ∧
    |y.y6 - p.c - y.y2 * (y.y5 - p.b) - y.y3 * (y.y4 - p.a)| < 3 / 8 := by
  have := tube_boundsW hT h2 h3 p y hp
  rw [hF, Phi_inv_F0] at this
  exact this

/-- Tube condition of a plane of the family `σθ₃`, in the coordinates of `y` (simplified). -/
theorem tube_F3W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F3) (y : H) (hp : rPlane L2 L3 LT p y < 3 * LT / 8) :
    |y.y2 - 1 - p.a| < 3 / 32 ∧ |y.y3 - 1 - p.b| < 3 / 32 ∧
    |y.y6 - p.c + p.a * (1 - y.y5) + p.b * (1 - y.y4) - 1 - y.y4 - y.y5| < 3 / 8 := by
  obtain ⟨h4, h5, h6⟩ := tube_boundsW hT h2 h3 p y hp
  rw [hF, Phi_inv_F3] at h4 h5 h6
  refine ⟨abs_lt_of_eq' h4 ?_, abs_lt_of_eq' h5 ?_, abs_lt_of_eq' h6 ?_⟩ <;> simp only [Phi3inv] <;> ring

/-- Tube condition of a plane of the family `σθ₁`, in the coordinates of `y` (simplified). -/
theorem tube_F1W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F1) (y : H) (hp : rPlane L2 L3 LT p y < 3 * LT / 8) :
    |y.y2 - p.a| < 3 / 32 ∧ |1 - y.y5 - p.b| < 3 / 32 ∧
    |y.y1 - p.c + y.y4 * (1 - y.y5 - p.b) + p.a - p.a * y.y3| < 3 / 8 := by
  obtain ⟨h4, h5, h6⟩ := tube_boundsW hT h2 h3 p y hp
  rw [hF, Phi_inv_F1] at h4 h5 h6
  refine ⟨abs_lt_of_eq' h4 ?_, abs_lt_of_eq' h5 ?_, abs_lt_of_eq' h6 ?_⟩ <;> simp only [Phi1inv] <;> ring

/-- Tube condition of a plane of the family `σθ₂`, in the coordinates of `y` (simplified). -/
theorem tube_F2W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    (p : PlaneIdx) (hF : p.F = Fam.F2) (y : H) (hp : rPlane L2 L3 LT p y < 3 * LT / 8) :
    |y.y4 - 1 - p.a| < 3 / 32 ∧ |y.y3 - p.b| < 3 / 32 ∧
    |y.y1 - y.y3 - p.c - (y.y2 - 1) * (y.y3 - p.b) - y.y5 - p.a * y.y5| < 3 / 8 := by
  obtain ⟨h4, h5, h6⟩ := tube_boundsW hT h2 h3 p y hp
  rw [hF, Phi_inv_F2] at h4 h5 h6
  refine ⟨abs_lt_of_eq' h4 ?_, abs_lt_of_eq' h5 ?_, abs_lt_of_eq' h6 ?_⟩ <;> simp only [Phi2inv] <;> ring

/-- Two different planes of the same family have disjoint tubes (the separation lemma for the planes, case (a), in coordinates). -/
theorem tubes_same_familyW {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hF : p.F = q.F) (hpq : p ≠ q) (y : H) (hp : rPlane L2 L3 LT p y < 3 * LT / 8)
    (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  obtain ⟨p4, p5, p6⟩ := tube_boundsW hT h2 h3 p y hp
  obtain ⟨q4, q5, q6⟩ := tube_boundsW hT h2 h3 q y hq
  rw [← hF] at q4 q5 q6
  have ha : p.a = q.a := int_eq_of_closeW _ _ _ p4 q4
  have hb : p.b = q.b := int_eq_of_closeW _ _ _ p5 q5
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
theorem tubes_cross01W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F0) (hqF : q.F = Fam.F1) (y : H)
    (hp : rPlane L2 L3 LT p y < 3 * LT / 8) (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  obtain ⟨-, p5, -⟩ := tube_F0W hT h2 h3 p hpF y hp
  obtain ⟨-, q5, -⟩ := tube_F1W hT h2 h3 q hqF y hq
  have : p.b = 1 - q.b := by
    refine int_eq_of_closeW y.y5 _ _ p5 ?_
    rw [abs_lt] at q5 ⊢; push_cast; constructor <;> linarith [q5.1, q5.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σ`-plane and a `σθ₂`-plane are disjoint (parity of `y⁴`). -/
theorem tubes_cross02W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F0) (hqF : q.F = Fam.F2) (y : H)
    (hp : rPlane L2 L3 LT p y < 3 * LT / 8) (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  obtain ⟨p4, -, -⟩ := tube_F0W hT h2 h3 p hpF y hp
  obtain ⟨q4, -, -⟩ := tube_F2W hT h2 h3 q hqF y hq
  have : p.a = 1 + q.a := by
    refine int_eq_of_closeW y.y4 _ _ p4 ?_
    rw [abs_lt] at q4 ⊢; push_cast; constructor <;> linarith [q4.1, q4.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σθ₁`-plane and a `σθ₃`-plane are disjoint (parity of `y²`). -/
theorem tubes_cross13W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F1) (hqF : q.F = Fam.F3) (y : H)
    (hp : rPlane L2 L3 LT p y < 3 * LT / 8) (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  obtain ⟨p2, -, -⟩ := tube_F1W hT h2 h3 p hpF y hp
  obtain ⟨q2, -, -⟩ := tube_F3W hT h2 h3 q hqF y hq
  have : p.a = 1 + q.a := by
    refine int_eq_of_closeW y.y2 _ _ p2 ?_
    rw [abs_lt] at q2 ⊢; push_cast; constructor <;> linarith [q2.1, q2.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σθ₂`-plane and a `σθ₃`-plane are disjoint (parity of `y³`). -/
theorem tubes_cross23W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F2) (hqF : q.F = Fam.F3) (y : H)
    (hp : rPlane L2 L3 LT p y < 3 * LT / 8) (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  obtain ⟨-, p3, -⟩ := tube_F2W hT h2 h3 p hpF y hp
  obtain ⟨-, q3, -⟩ := tube_F3W hT h2 h3 q hqF y hq
  have : p.b = 1 + q.b := by
    refine int_eq_of_closeW y.y3 _ _ p3 ?_
    rw [abs_lt] at q3 ⊢; push_cast; constructor <;> linarith [q3.1, q3.2]
  have := p.par; have := q.par
  simp only [Fam.par] at *; omega

/-- Tubes of a `σ`-plane and a `σθ₃`-plane are disjoint (the odd integer of the separation lemma, (b)). -/
theorem tubes_cross03W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F0) (hqF : q.F = Fam.F3) (y : H)
    (hp : rPlane L2 L3 LT p y < 3 * LT / 8) (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  obtain ⟨p4, p5, p6⟩ := tube_F0W hT h2 h3 p hpF y hp
  obtain ⟨q2, q3, q6⟩ := tube_F3W hT h2 h3 q hqF y hq
  have key : (y.y6 - q.c + q.a * (1 - y.y5) + q.b * (1 - y.y4) - 1 - y.y4 - y.y5) -
      (y.y6 - p.c - y.y2 * (y.y5 - p.b) - y.y3 * (y.y4 - p.a)) =
      ((p.c - q.c + q.a + q.b - q.a * p.b - q.b * p.a - 1 - p.a - p.b : ℤ) : ℝ) +
      ((y.y2 - 1 - q.a) * (y.y5 - p.b) + (y.y3 - 1 - q.b) * (y.y4 - p.a)) := by
    push_cast; ring
  have r1 : |(y.y2 - 1 - q.a) * (y.y5 - p.b)| < 1 / 64 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y.y2 - 1 - (q.a : ℝ)), abs_nonneg (y.y5 - (p.b : ℝ))]
  have r2 : |(y.y3 - 1 - q.b) * (y.y4 - p.a)| < 1 / 64 := by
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
theorem tubes_cross12W {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpF : p.F = Fam.F1) (hqF : q.F = Fam.F2) (y : H)
    (hp : rPlane L2 L3 LT p y < 3 * LT / 8) (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  obtain ⟨p2, p5, p6⟩ := tube_F1W hT h2 h3 p hpF y hp
  obtain ⟨q4, q3, q6⟩ := tube_F2W hT h2 h3 q hqF y hq
  have key : (y.y1 - p.c + y.y4 * (1 - y.y5 - p.b) + p.a - p.a * y.y3) -
      (y.y1 - y.y3 - q.c - (y.y2 - 1) * (y.y3 - q.b) - y.y5 - q.a * y.y5) =
      ((q.c - p.c + p.a + q.b - p.a * q.b + 1 - p.b + q.a - q.a * p.b : ℤ) : ℝ) +
      ((y.y4 - 1 - q.a) * (1 - y.y5 - p.b) + (y.y2 - p.a) * (y.y3 - q.b)) := by
    push_cast; ring
  have r1 : |(y.y4 - 1 - q.a) * (1 - y.y5 - p.b)| < 1 / 64 := by
    rw [abs_mul]; nlinarith [abs_nonneg (y.y4 - 1 - (q.a : ℝ)), abs_nonneg (1 - y.y5 - (p.b : ℝ))]
  have r2 : |(y.y2 - p.a) * (y.y3 - q.b)| < 1 / 64 := by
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

Proof plan (the proof of the separation lemma, with coordinates instead of curves): reduce by
`rPlane_Pihat`-type transport to `p = (F0,a,b,c)` or to the pair of partner families. Write the
three tube conditions as `|L₂(y⁴−a)| < L_T/4`, `|L₃(y⁵−b)| < L_T/4`,
`|L_T(y⁶ − c − y²(y⁵−b) − y³(y⁴−a))| < L_T/4` (and the transported ones, `Phi3_apply`,
`Phi1_apply`, `Phi2_apply`, `Phi3inv` …). Different base labels: two even integers at distance
`< 1/8` coincide. Same base labels: the third coordinates differ by `|c − c'| ≥ 2 > 1/2`. Partner
families `σ`/`σθ₃` (`sep_b_odd` in `Nil/Separation.lean`): the third coordinates differ by an odd
integer up to products of two quantities of size `≤ 1/16` (here `4L_T ≤ L₂, L₃` is used). Other
pairs: a base coordinate is even for one and odd for the other (`sep_c_base`). Alternatively: the
curve `t ↦ g·n·s(tx)` has length `≤ r_P`, so the metric statement of the separation lemma applies. -/
theorem tubes_disjointW {L2 L3 LT : ℝ} (hT : 0 < LT) (h2 : 4 * LT ≤ L2) (h3 : 4 * LT ≤ L3)
    {p q : PlaneIdx} (hpq : p ≠ q) (y : H) (hp : rPlane L2 L3 LT p y < 3 * LT / 8)
    (hq : rPlane L2 L3 LT q y < 3 * LT / 8) : False := by
  by_cases hF : p.F = q.F
  · exact tubes_same_familyW hT h2 h3 hF hpq y hp hq
  rcases hFp : p.F with _ | _ | _ | _ <;> rcases hFq : q.F with _ | _ | _ | _ <;>
    rw [hFp, hFq] at hF <;> first
    | exact absurd rfl hF
    | exact tubes_cross01W hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross01W hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross02W hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross02W hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross03W hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross03W hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross12W hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross12W hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross13W hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross13W hT h2 h3 hFq hFp y hq hp
    | exact tubes_cross23W hT h2 h3 hFp hFq y hp hq
    | exact tubes_cross23W hT h2 h3 hFq hFp y hq hp

end EinsteinSmallDiameter.Construction
