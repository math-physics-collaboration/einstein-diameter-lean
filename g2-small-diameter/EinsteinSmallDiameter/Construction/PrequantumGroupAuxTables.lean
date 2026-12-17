import EinsteinSmallDiameter.Construction.PrequantumGroupAuxRules

/-!
# Normal words and right-multiplication tables (lemma `presentation_lift`, stage 2)

(Generated file.)  In a group with `Rules` (the 30 rewriting
rules of the presentation): the `Γ`-law `N(x) N(y) = N(x ⋆ y)`, normal words `t₁^p t₂^q N(x)`, and the
eight tables `W(n) · g_i = W(rm_i n)` for `p, q ∈ {0,1}`, proved by collecting with the rules.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace EinsteinSmallDiameter.Construction.PrequantumCert
namespace GroupAux

/-- Exponent vectors of normal words `t₁^p t₂^q a^{x₀} b^{x₁} c^{x₂} d^{x₃} z^{x₄} w^{x₅}`. -/
@[ext] structure Nrm where
  p : ℤ
  q : ℤ
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ

/-- Normal exponent vectors: `p, q ∈ {0, 1}`. -/
def Nrm.IsN (n : Nrm) : Prop := (n.p = 0 ∨ n.p = 1) ∧ (n.q = 0 ∨ n.q = 1)

/-- Right multiplication by the generator `t1` on normal vectors (`0`-th table). -/
def Nrm.rm0 (n : Nrm) : Nrm :=
  ⟨(1 + -n.p), (n.q),
    (-n.q + -n.x0),
    (-n.q + -n.x1),
    (n.p + (-2) * n.p * n.q + n.q + n.x2),
    (n.p + (-2) * n.p * n.q + n.q + n.x3),
    ((-2) * n.p * n.q + (-8) * n.p * n.q * n.x1 + 4 * n.p * n.x1 + n.q + 4 * n.q * n.x1 + (-2) * n.x1 + -n.x4),
    ((-2) * n.p * n.q + (-8) * n.p * n.q * n.x0 + 4 * n.p * n.x0 + n.q + 4 * n.q * n.x0 + (-2) * n.x0 + -n.x5)⟩

/-- Right multiplication by the generator `t2` on normal vectors (`1`-th table). -/
def Nrm.rm1 (n : Nrm) : Nrm :=
  ⟨(n.p), (1 + -n.q),
    (n.q + n.x0),
    (n.q + n.x1),
    (-n.x2),
    (-n.x3),
    (2 * n.x2 + -n.x4),
    (2 * n.x3 + -n.x5)⟩

/-- Right multiplication by the generator `a` on normal vectors (`2`-th table). -/
def Nrm.rm2 (n : Nrm) : Nrm :=
  ⟨(n.p), (n.q),
    (1 + n.x0),
    (n.x1),
    (n.x2),
    (n.x3),
    ((-2) * n.x2 + 2 * n.x3 + n.x4),
    ((-2) * n.x2 + (-2) * n.x3 + n.x5)⟩

/-- Right multiplication by the generator `b` on normal vectors (`3`-th table). -/
def Nrm.rm3 (n : Nrm) : Nrm :=
  ⟨(n.p), (n.q),
    (n.x0),
    (1 + n.x1),
    (n.x2),
    (n.x3),
    ((-2) * n.x2 + (-2) * n.x3 + n.x4),
    (2 * n.x2 + (-2) * n.x3 + n.x5)⟩

/-- Right multiplication by the generator `c` on normal vectors (`4`-th table). -/
def Nrm.rm4 (n : Nrm) : Nrm :=
  ⟨(n.p), (n.q),
    (n.x0),
    (n.x1),
    (1 + n.x2),
    (n.x3),
    (n.x4),
    (n.x5)⟩

/-- Right multiplication by the generator `d` on normal vectors (`5`-th table). -/
def Nrm.rm5 (n : Nrm) : Nrm :=
  ⟨(n.p), (n.q),
    (n.x0),
    (n.x1),
    (n.x2),
    (1 + n.x3),
    (n.x4),
    (n.x5)⟩

/-- Right multiplication by the generator `z` on normal vectors (`6`-th table). -/
def Nrm.rm6 (n : Nrm) : Nrm :=
  ⟨(n.p), (n.q),
    (n.x0),
    (n.x1),
    (n.x2),
    (n.x3),
    (1 + n.x4),
    (n.x5)⟩

/-- Right multiplication by the generator `w` on normal vectors (`7`-th table). -/
def Nrm.rm7 (n : Nrm) : Nrm :=
  ⟨(n.p), (n.q),
    (n.x0),
    (n.x1),
    (n.x2),
    (n.x3),
    (n.x4),
    (1 + n.x5)⟩

/-- Right multiplication tables `rm_i`. -/
def Nrm.rm (i : Fin 8) : Nrm → Nrm :=
  ![Nrm.rm0, Nrm.rm1, Nrm.rm2, Nrm.rm3, Nrm.rm4, Nrm.rm5, Nrm.rm6, Nrm.rm7] i

variable {E : Type*} [Group E]

/-- The normal word of `n` with tail `r`. -/
def Nrm.W (t1 t2 a b c d z w : E) (n : Nrm) (r : E) : E :=
  t1 ^ n.p * (t2 ^ n.q * (a ^ n.x0 * (b ^ n.x1 * (c ^ n.x2 * (d ^ n.x3 * (z ^ n.x4 * (w ^ n.x5 * r)))))))

/-- Product of the six `Γ`-generators with tail `r`. -/
def GG (a b c d z w : E) (x0 x1 x2 x3 x4 x5 : ℤ) (r : E) : E :=
  a ^ x0 * (b ^ x1 * (c ^ x2 * (d ^ x3 * (z ^ x4 * (w ^ x5 * r)))))

/-- The `Γ`-law: `N(x) N(y) = N(x ⋆ y)`. -/
theorem gam_law {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w)
    (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℤ) (r : E) :
    GG a b c d z w x0 x1 x2 x3 x4 x5 (GG a b c d z w y0 y1 y2 y3 y4 y5 r) =
    GG a b c d z w (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3)
      (x4 + y4 - 2 * x2 * y0 + 2 * x3 * y0 - 2 * x2 * y1 - 2 * x3 * y1)
      (x5 + y5 - 2 * x2 * y0 - 2 * x3 * y0 + 2 * x2 * y1 - 2 * x3 * y1) r := by
  simp only [GG, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, mm]
  ring_nf

/-- Table 0: `W(n) · t1 = W(rm_0 n)` for normal `n`. -/
theorem Rules.tab0 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (t1 ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm0 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm0, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- Table 1: `W(n) · t2 = W(rm_1 n)` for normal `n`. -/
theorem Rules.tab1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (t2 ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm1 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm1, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- Table 2: `W(n) · a = W(rm_2 n)` for normal `n`. -/
theorem Rules.tab2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (a ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm2 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm2, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- Table 3: `W(n) · b = W(rm_3 n)` for normal `n`. -/
theorem Rules.tab3 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (b ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm3 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm3, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- Table 4: `W(n) · c = W(rm_4 n)` for normal `n`. -/
theorem Rules.tab4 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (c ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm4 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm4, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- Table 5: `W(n) · d = W(rm_5 n)` for normal `n`. -/
theorem Rules.tab5 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (d ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm5 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm5, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- Table 6: `W(n) · z = W(rm_6 n)` for normal `n`. -/
theorem Rules.tab6 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (z ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm6 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm6, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- Table 7: `W(n) · w = W(rm_7 n)` for normal `n`. -/
theorem Rules.tab7 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (n : Nrm) (hn : n.IsN) :
    Nrm.W t1 t2 a b c d z w n (w ^ (1:ℤ) * 1) = Nrm.W t1 t2 a b c d z w (Nrm.rm7 n) 1 := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp only [Nrm.W, Nrm.rm7, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, zpow_zero, zpow_one t1, zpow_one t2, one_mul, R.sw_ba, R.sw_ca, R.sw_da, R.sw_cb, R.sw_db, R.sw_dc, R.sw_za, R.sw_zb, R.sw_zc, R.sw_zd, R.sw_wa, R.sw_wb, R.sw_wc, R.sw_wd, R.sw_wz, R.sw_at1, R.sw_bt1, R.sw_ct1, R.sw_dt1, R.sw_zt1, R.sw_wt1, R.sw_at2, R.sw_bt2, R.sw_ct2, R.sw_dt2, R.sw_zt2, R.sw_wt2, R.sw_t21, R.sw_p1, R.sw_p2, mm] <;> ring_nf <;> simp only [zpow_zero, zpow_one, one_mul]

/-- `rm_i` preserves normal vectors. -/
theorem Nrm.rm_isN (i : Fin 8) (n : Nrm) (hn : n.IsN) : (Nrm.rm i n).IsN := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn ⊢
  fin_cases i <;> simp [Nrm.rm, Nrm.rm0, Nrm.rm1, Nrm.rm2, Nrm.rm3, Nrm.rm4, Nrm.rm5, Nrm.rm6, Nrm.rm7] <;> omega

/-- The eight tables in an arbitrary group satisfying the 30 relators. -/
theorem tabE (f : Fin 8 → E) (hf : ∀ j, evalWord f (relWord j) = 1) (i : Fin 8) (n : Nrm)
    (hn : n.IsN) :
    Nrm.W (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) n 1 * f i =
      Nrm.W (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (Nrm.rm i n) 1 := by
  have R := rules_of_relators f hf
  have e : Nrm.W (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) n 1 * f i =
      Nrm.W (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) n (f i ^ (1:ℤ) * 1) := by
    simp only [Nrm.W, mul_one, zpow_one]; simp only [mul_assoc]
  rw [e]
  fin_cases i
  · exact R.tab0 n hn
  · exact R.tab1 n hn
  · exact R.tab2 n hn
  · exact R.tab3 n hn
  · exact R.tab4 n hn
  · exact R.tab5 n hn
  · exact R.tab6 n hn
  · exact R.tab7 n hn

end GroupAux
end EinsteinSmallDiameter.Construction.PrequantumCert

