import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The group `H`

`H` is `ℝ⁶` with the group law below.  Here: the group law, the inverse, the centre,
two-step nilpotency, and the diagonal sign maps (the lemma on the groups `Π ⊂ Π̂`, (b), the algebraic part).
-/

namespace EinsteinSmallDiameter.Nil

/-- The underlying set of the group `H`: `ℝ⁶` with coordinates `y¹,…,y⁶`
(fields `y1,…,y6`). -/
@[ext] structure H where
  y1 : ℝ
  y2 : ℝ
  y3 : ℝ
  y4 : ℝ
  y5 : ℝ
  y6 : ℝ

namespace H

/-- The group law:
`a·y = (a¹+y¹+a²y³+a⁴y⁵, a²+y², a³+y³, a⁴+y⁴, a⁵+y⁵, a⁶+y⁶+a²y⁵+a³y⁴)`. -/
instance : Mul H :=
  ⟨fun a y => ⟨a.y1 + y.y1 + a.y2 * y.y3 + a.y4 * y.y5, a.y2 + y.y2, a.y3 + y.y3, a.y4 + y.y4,
    a.y5 + y.y5, a.y6 + y.y6 + a.y2 * y.y5 + a.y3 * y.y4⟩⟩

/-- The neutral element `0` of `H`. -/
instance : One H := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- The inverse for the group law:
`a⁻¹ = (-a¹+a²a³+a⁴a⁵, -a², -a³, -a⁴, -a⁵, -a⁶+a²a⁵+a³a⁴)`. -/
instance : Inv H :=
  ⟨fun a => ⟨-a.y1 + a.y2 * a.y3 + a.y4 * a.y5, -a.y2, -a.y3, -a.y4, -a.y5,
    -a.y6 + a.y2 * a.y5 + a.y3 * a.y4⟩⟩

section coordinates
variable (a y : H)

@[simp] lemma mul_y1 : (a * y).y1 = a.y1 + y.y1 + a.y2 * y.y3 + a.y4 * y.y5 := rfl
@[simp] lemma mul_y2 : (a * y).y2 = a.y2 + y.y2 := rfl
@[simp] lemma mul_y3 : (a * y).y3 = a.y3 + y.y3 := rfl
@[simp] lemma mul_y4 : (a * y).y4 = a.y4 + y.y4 := rfl
@[simp] lemma mul_y5 : (a * y).y5 = a.y5 + y.y5 := rfl
@[simp] lemma mul_y6 : (a * y).y6 = a.y6 + y.y6 + a.y2 * y.y5 + a.y3 * y.y4 := rfl
@[simp] lemma one_y1 : (1 : H).y1 = 0 := rfl
@[simp] lemma one_y2 : (1 : H).y2 = 0 := rfl
@[simp] lemma one_y3 : (1 : H).y3 = 0 := rfl
@[simp] lemma one_y4 : (1 : H).y4 = 0 := rfl
@[simp] lemma one_y5 : (1 : H).y5 = 0 := rfl
@[simp] lemma one_y6 : (1 : H).y6 = 0 := rfl
@[simp] lemma inv_y1 : (a⁻¹).y1 = -a.y1 + a.y2 * a.y3 + a.y4 * a.y5 := rfl
@[simp] lemma inv_y2 : (a⁻¹).y2 = -a.y2 := rfl
@[simp] lemma inv_y3 : (a⁻¹).y3 = -a.y3 := rfl
@[simp] lemma inv_y4 : (a⁻¹).y4 = -a.y4 := rfl
@[simp] lemma inv_y5 : (a⁻¹).y5 = -a.y5 := rfl
@[simp] lemma inv_y6 : (a⁻¹).y6 = -a.y6 + a.y2 * a.y5 + a.y3 * a.y4 := rfl

end coordinates

/-- A direct computation shows that this product is associative,
with neutral element `0` and inverse `a⁻¹ = …`.  The group structure on `H`. -/
instance instGroup : Group H :=
  Group.ofLeftAxioms
    (fun a b c => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp)
    (fun a => by ext <;> simp <;> ring)

/-- The group law is associative. -/
theorem mul_assoc' (a b c : H) : a * b * c = a * (b * c) := mul_assoc a b c

/-- `0 · y = y = y · 0` for the neutral element. -/
theorem one_mul_eq (y : H) : 1 * y = y := one_mul y

/-- The inverse is given by the explicit formula (`a⁻¹` is the right inverse as well). -/
theorem mul_inv_eq_one (a : H) : a * a⁻¹ = 1 := mul_inv_cancel a

/-- Build an element of `H` from its six coordinates. -/
abbrev mk6 (a b c d e f : ℝ) : H := ⟨a, b, c, d, e, f⟩

/-! ### Centre and two-step nilpotency -/

/-- The centre of `H` is `{y²=y³=y⁴=y⁵=0}`. -/
theorem mem_center_iff (a : H) :
    a ∈ Subgroup.center H ↔ a.y2 = 0 ∧ a.y3 = 0 ∧ a.y4 = 0 ∧ a.y5 = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have e3 := congrArg H.y1 (h ⟨0, 0, 1, 0, 0, 0⟩)
    have e2 := congrArg H.y1 (h ⟨0, 1, 0, 0, 0, 0⟩)
    have e5 := congrArg H.y1 (h ⟨0, 0, 0, 0, 1, 0⟩)
    have e4 := congrArg H.y1 (h ⟨0, 0, 0, 1, 0, 0⟩)
    simp at e3 e2 e5 e4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h2, h3, h4, h5⟩ z
    ext <;> simp [h2, h3, h4, h5] <;> ring

/-- The quotient by the centre is abelian: every commutator `a b a⁻¹ b⁻¹` lies in the
centre. -/
theorem commutator_mem_center (a b : H) : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center H := by
  rw [mem_center_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- The quotient by the centre is abelian, as a statement about the quotient group. -/
theorem quotient_center_comm (a b : H ⧸ Subgroup.center H) : a * b = b * a := by
  induction a using QuotientGroup.induction_on with | _ a => ?_
  induction b using QuotientGroup.induction_on with | _ b => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, mem_center_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- `H` is not commutative (so the centre is a proper subgroup). -/
theorem not_comm : ¬ ∀ a b : H, a * b = b * a := by
  intro h
  have := congrArg H.y1 (h ⟨0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, 0⟩)
  simp at this

/-- `H` is two-step nilpotent: `H` is nilpotent of nilpotency class exactly `2`. -/
theorem nilpotencyClass_eq_two : ∃ _ : Group.IsNilpotent H, Group.nilpotencyClass H = 2 := by
  have h2 : Subgroup.upperCentralSeries H 2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
    intro y
    exact commutator_mem_center x y
  have : Group.IsNilpotent H := ⟨⟨2, h2⟩⟩
  refine ⟨this, le_antisymm ?_ ?_⟩
  · exact Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp h2
  · by_contra hlt
    have hle : Group.nilpotencyClass H ≤ 1 := by omega
    have h1 : Subgroup.upperCentralSeries H 1 = ⊤ := Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hle
    rw [Subgroup.upperCentralSeries_one] at h1
    apply not_comm
    intro a b
    have ha : a ∈ Subgroup.center H := by rw [h1]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm

/-! ### Diagonal sign maps (the lemma on the groups `Π ⊂ Π̂`, (b), algebraic part) -/

/-- The diagonal map `y ↦ (s₁y¹, …, s₆y⁶)` (for a diagonal matrix `g = diag(g₁,…,g₆)`
we also write `g` for the map `y ↦ (g₁y¹,…,g₆y⁶)`). -/
def signMap (s1 s2 s3 s4 s5 s6 : ℝ) (y : H) : H :=
  ⟨s1 * y.y1, s2 * y.y2, s3 * y.y3, s4 * y.y4, s5 * y.y5, s6 * y.y6⟩

@[simp] lemma signMap_y1 (s1 s2 s3 s4 s5 s6 : ℝ) (y : H) :
    (signMap s1 s2 s3 s4 s5 s6 y).y1 = s1 * y.y1 := rfl
@[simp] lemma signMap_y2 (s1 s2 s3 s4 s5 s6 : ℝ) (y : H) :
    (signMap s1 s2 s3 s4 s5 s6 y).y2 = s2 * y.y2 := rfl
@[simp] lemma signMap_y3 (s1 s2 s3 s4 s5 s6 : ℝ) (y : H) :
    (signMap s1 s2 s3 s4 s5 s6 y).y3 = s3 * y.y3 := rfl
@[simp] lemma signMap_y4 (s1 s2 s3 s4 s5 s6 : ℝ) (y : H) :
    (signMap s1 s2 s3 s4 s5 s6 y).y4 = s4 * y.y4 := rfl
@[simp] lemma signMap_y5 (s1 s2 s3 s4 s5 s6 : ℝ) (y : H) :
    (signMap s1 s2 s3 s4 s5 s6 y).y5 = s5 * y.y5 := rfl
@[simp] lemma signMap_y6 (s1 s2 s3 s4 s5 s6 : ℝ) (y : H) :
    (signMap s1 s2 s3 s4 s5 s6 y).y6 = s6 * y.y6 := rfl

/-- Proof of the lemma on the groups `Π ⊂ Π̂`, (b): a diagonal sign matrix `g` is an automorphism of the
group law if and only if `g₁ = g₂g₃ = g₄g₅` and `g₆ = g₂g₅ = g₃g₄`.
(Here for arbitrary real diagonal entries, which is stronger than the case of entries `±1`;
"automorphism" is read as "the map is multiplicative".) -/
theorem signMap_mul_iff (s1 s2 s3 s4 s5 s6 : ℝ) :
    (∀ a y : H, signMap s1 s2 s3 s4 s5 s6 (a * y) =
        signMap s1 s2 s3 s4 s5 s6 a * signMap s1 s2 s3 s4 s5 s6 y) ↔
      (s1 = s2 * s3 ∧ s1 = s4 * s5) ∧ (s6 = s2 * s5 ∧ s6 = s3 * s4) := by
  constructor
  · intro h
    have e1 := congrArg H.y1 (h ⟨0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, 0⟩)
    have e2 := congrArg H.y1 (h ⟨0, 0, 0, 1, 0, 0⟩ ⟨0, 0, 0, 0, 1, 0⟩)
    have e3 := congrArg H.y6 (h ⟨0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 1, 0⟩)
    have e4 := congrArg H.y6 (h ⟨0, 0, 1, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0⟩)
    simp at e1 e2 e3 e4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ a y
    ext <;> simp
    · linear_combination (a.y2 * y.y3) * h1 + (a.y4 * y.y5) * h2
    · ring
    · ring
    · ring
    · ring
    · linear_combination (a.y2 * y.y5) * h3 + (a.y3 * y.y4) * h4

/-- The sign map `y ↦ (s₁y¹,…,s₆y⁶)` as an automorphism of `H`, for entries `±1` (squares equal
to `1`) satisfying the criterion of `signMap_mul_iff`. -/
def signAut (s1 s2 s3 s4 s5 s6 : ℝ)
    (h : (s1 = s2 * s3 ∧ s1 = s4 * s5) ∧ (s6 = s2 * s5 ∧ s6 = s3 * s4))
    (hsq : s1 * s1 = 1 ∧ s2 * s2 = 1 ∧ s3 * s3 = 1 ∧ s4 * s4 = 1 ∧ s5 * s5 = 1 ∧ s6 * s6 = 1) :
    H ≃* H where
  toFun := signMap s1 s2 s3 s4 s5 s6
  invFun := signMap s1 s2 s3 s4 s5 s6
  left_inv y := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsq
    ext <;> simp [← mul_assoc, a1, a2, a3, a4, a5, a6]
  right_inv y := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsq
    ext <;> simp [← mul_assoc, a1, a2, a3, a4, a5, a6]
  map_mul' := (signMap_mul_iff s1 s2 s3 s4 s5 s6).mpr h

/-- `g_σ = diag(+,+,+,-,-,-)` as an automorphism of `H`. -/
def gσ : H ≃* H := signAut 1 1 1 (-1) (-1) (-1) (by norm_num) (by norm_num)
/-- `g₁ = diag(-,-,+,-,+,-)` as an automorphism of `H`. -/
def g1 : H ≃* H := signAut (-1) (-1) 1 (-1) 1 (-1) (by norm_num) (by norm_num)
/-- `g₂ = diag(-,+,-,+,-,-)` as an automorphism of `H`. -/
def g2 : H ≃* H := signAut (-1) 1 (-1) 1 (-1) (-1) (by norm_num) (by norm_num)
/-- `g₃ = g₁g₂ = diag(+,-,-,-,-,+)` as an automorphism of `H`. -/
def g3 : H ≃* H := signAut 1 (-1) (-1) (-1) (-1) 1 (by norm_num) (by norm_num)

@[simp] lemma gσ_apply (y : H) : gσ y = ⟨y.y1, y.y2, y.y3, -y.y4, -y.y5, -y.y6⟩ := by
  ext <;> simp [gσ, signAut]
@[simp] lemma g1_apply (y : H) : g1 y = ⟨-y.y1, -y.y2, y.y3, -y.y4, y.y5, -y.y6⟩ := by
  ext <;> simp [g1, signAut]
@[simp] lemma g2_apply (y : H) : g2 y = ⟨-y.y1, y.y2, -y.y3, y.y4, -y.y5, -y.y6⟩ := by
  ext <;> simp [g2, signAut]
@[simp] lemma g3_apply (y : H) : g3 y = ⟨y.y1, -y.y2, -y.y3, -y.y4, -y.y5, y.y6⟩ := by
  ext <;> simp [g3, signAut]

/-- `g₃ = g₁ g₂` (as the composite `y ↦ g₁(g₂ y)`; the sign matrices commute). -/
theorem g3_eq : ∀ y : H, g3 y = g1 (g2 y) := by
  intro y; ext <;> simp

/-- `g_σ g₁ = diag(-,-,+,+,-,+)` as an automorphism of `H`. -/
def gσ1 : H ≃* H := signAut (-1) (-1) 1 1 (-1) 1 (by norm_num) (by norm_num)
/-- `g_σ g₂ = diag(-,+,-,-,+,+)` as an automorphism of `H`. -/
def gσ2 : H ≃* H := signAut (-1) 1 (-1) (-1) 1 1 (by norm_num) (by norm_num)
/-- `g_σ g₃ = diag(+,-,-,+,+,-)` as an automorphism of `H`. -/
def gσ3 : H ≃* H := signAut 1 (-1) (-1) 1 1 (-1) (by norm_num) (by norm_num)

@[simp] lemma gσ1_apply (y : H) : gσ1 y = ⟨-y.y1, -y.y2, y.y3, y.y4, -y.y5, y.y6⟩ := by
  ext <;> simp [gσ1, signAut]
@[simp] lemma gσ2_apply (y : H) : gσ2 y = ⟨-y.y1, y.y2, -y.y3, -y.y4, y.y5, y.y6⟩ := by
  ext <;> simp [gσ2, signAut]
@[simp] lemma gσ3_apply (y : H) : gσ3 y = ⟨y.y1, -y.y2, -y.y3, y.y4, y.y5, -y.y6⟩ := by
  ext <;> simp [gσ3, signAut]
@[simp] lemma refl_apply (y : H) : (MulEquiv.refl H) y = y := rfl

end H

end EinsteinSmallDiameter.Nil
