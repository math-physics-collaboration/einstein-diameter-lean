import EinsteinSmallDiameter.Nil.PlanesProps

/-!
# The affine transport lemma (algebraic part) and the lemma on the planes, part (a)

The maps `Φ_F = L_{q_F} ∘ A_F`, with `A_F` an automorphism of `H` which acts on the
abelian coordinates `y²,…,y⁵` by a signed permutation, their coordinate formulas, and the images
of the planes.  The statements about pull-backs of the coframe, isometry and invariance of
`J₀, Ω₀, F₀` are not formalised (they need differential forms).
-/

namespace EinsteinSmallDiameter.Nil

open H Ix Fam

/-- `A_{σθ₃}`: `y ↦ (y¹, y⁴, y⁵, -y², -y³, y⁶ - y³y⁴ - y²y⁵)`; on the coframe
`A^*(e¹,…,e⁶) = (e¹,e⁴,e⁵,-e²,-e³,e⁶)`.  An automorphism of `H`. -/
def A3 : H ≃* H where
  toFun y := ⟨y.y1, y.y4, y.y5, -y.y2, -y.y3, y.y6 - y.y3 * y.y4 - y.y2 * y.y5⟩
  invFun z := ⟨z.y1, -z.y4, -z.y5, z.y2, z.y3, z.y6 - z.y5 * z.y2 - z.y4 * z.y3⟩
  left_inv y := by ext <;> simp <;> ring
  right_inv z := by ext <;> simp <;> ring
  map_mul' a b := by ext <;> simp <;> ring

/-- `A_{σθ₁}`: `y ↦ (y⁶ - y³y⁴, y⁴, -y³, -y², -y⁵, -y¹ + y²y³)`; on the coframe
`(e⁶,e⁴,-e³,-e²,-e⁵,-e¹)`. -/
def A1 : H ≃* H where
  toFun y := ⟨y.y6 - y.y3 * y.y4, y.y4, -y.y3, -y.y2, -y.y5, -y.y1 + y.y2 * y.y3⟩
  invFun z := ⟨z.y4 * z.y3 - z.y6, -z.y4, -z.y3, z.y2, -z.y5, z.y1 - z.y2 * z.y3⟩
  left_inv y := by ext <;> simp <;> ring
  right_inv z := by ext <;> simp <;> ring
  map_mul' a b := by ext <;> simp <;> ring

/-- `A_{σθ₂}`: `y ↦ (y⁶ - y³y⁴, y², y⁵, y⁴, -y³, y⁴y⁵ - y¹)`; on the coframe
`(e⁶,e²,e⁵,e⁴,-e³,-e¹)`. -/
def A2 : H ≃* H where
  toFun y := ⟨y.y6 - y.y3 * y.y4, y.y2, y.y5, y.y4, -y.y3, y.y4 * y.y5 - y.y1⟩
  invFun z := ⟨z.y4 * z.y3 - z.y6, z.y2, -z.y5, z.y4, z.y3, z.y1 - z.y4 * z.y5⟩
  left_inv y := by ext <;> simp <;> ring
  right_inv z := by ext <;> simp <;> ring
  map_mul' a b := by ext <;> simp <;> ring

/-- `q_{σθ₃} = (0,1,1,1,1,3)`. -/
def q3 : H := ⟨0, 1, 1, 1, 1, 3⟩
/-- `q_{σθ₁} = (0,0,1,0,1,0)`. -/
def q1 : H := ⟨0, 0, 1, 0, 1, 0⟩
/-- `q_{σθ₂} = (0,1,0,1,0,0)`. -/
def q2 : H := ⟨0, 1, 0, 1, 0, 0⟩

/-- `Φ_{σθ₃} = L_{q} ∘ A`. -/
def Phi3 : Equiv.Perm H := L q3 * ofAut A3
/-- `Φ_{σθ₁} = L_{q} ∘ A`. -/
def Phi1 : Equiv.Perm H := L q1 * ofAut A1
/-- `Φ_{σθ₂} = L_{q} ∘ A`. -/
def Phi2 : Equiv.Perm H := L q2 * ofAut A2

/-- The map `Φ_F` for `F = σ` (identity), `σθ₃`, `σθ₁`, `σθ₂`. -/
def Phi : Fam → Equiv.Perm H
  | F0 => 1 | F3 => Phi3 | F1 => Phi1 | F2 => Phi2

/-- Affine transport lemma, coordinates (`y = (u,v,w,a,b,c)`):
`Φ_{σθ₃}(y) = (u+b-w, a+1, b+1, 1-v, 1-w, c-aw-bv-v-w+3)`. -/
theorem Phi3_apply (y : H) : Phi3 y = ⟨y.y1 + y.y5 - y.y3, y.y4 + 1, y.y5 + 1, 1 - y.y2, 1 - y.y3,
    y.y6 - y.y4 * y.y3 - y.y5 * y.y2 - y.y2 - y.y3 + 3⟩ := by
  ext <;> simp [Phi3, A3, q3] <;> ring

/-- `Φ_{σθ₁}(y) =(c-aw, a, 1-w, -v, 1-b, -u+vw-v)`. -/
theorem Phi1_apply (y : H) : Phi1 y = ⟨y.y6 - y.y4 * y.y3, y.y4, 1 - y.y3, -y.y2, 1 - y.y5,
    -y.y1 + y.y2 * y.y3 - y.y2⟩ := by
  ext <;> simp [Phi1, A1, q1] <;> ring

/-- `Φ_{σθ₂}(y) =(c-aw+b-w, v+1, b, a+1, -w, ab-u-w)`. -/
theorem Phi2_apply (y : H) : Phi2 y = ⟨y.y6 - y.y4 * y.y3 + y.y5 - y.y3, y.y2 + 1, y.y5, y.y4 + 1,
    -y.y3, y.y4 * y.y5 - y.y1 - y.y3⟩ := by
  ext <;> simp [Phi2, A2, q2] <;> ring

/-- Table of the affine transport lemma: `Φ_F(0) = q_F`. -/
theorem Phi_zero : Phi3 1 = q3 ∧ Phi1 1 = q1 ∧ Phi2 1 = q2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp [Phi3, Phi1, Phi2, A3, A1, A2, q3, q1, q2])

/-- "`Φ_F = L_{q_F} ∘ A_F` with `A_F` an automorphism": here `A_F = L_{q_F}⁻¹ ∘ Φ_F`
is multiplicative, i.e. `A_F` is the automorphism `A3`, `A1`, `A2` (by construction).
The action on the abelian coordinates `y²,…,y⁵` is the signed permutation of the table: e.g. for
`σθ₃`, `(A y)^{2,3,4,5} = (y⁴, y⁵, -y², -y³)`. -/
theorem A_abelian_coordinates (y : H) :
    ((A3 y).y2, (A3 y).y3, (A3 y).y4, (A3 y).y5) = (y.y4, y.y5, -y.y2, -y.y3) ∧
    ((A1 y).y2, (A1 y).y3, (A1 y).y4, (A1 y).y5) = (y.y4, -y.y3, -y.y2, -y.y5) ∧
    ((A2 y).y2, (A2 y).y3, (A2 y).y4, (A2 y).y5) = (y.y2, y.y5, y.y4, -y.y3) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl


/-! ### Inverses and the images of the planes (the lemma on the planes, (a)) -/

/-- Explicit inverse of `Φ_{σθ₃}` (polynomial). -/
def Phi3inv (y : H) : H := ⟨y.y1 - y.y3 - y.y5 + 2, 1 - y.y4, 1 - y.y5, y.y2 - 1, y.y3 - 1,
  y.y6 + (y.y2 - 1) * (1 - y.y5) + (y.y3 - 1) * (1 - y.y4) + (1 - y.y4) + (1 - y.y5) - 3⟩
/-- Explicit inverse of `Φ_{σθ₁}`. -/
def Phi1inv (y : H) : H := ⟨-y.y6 + (-y.y4) * (1 - y.y3) + y.y4, -y.y4, 1 - y.y3, y.y2, 1 - y.y5,
  y.y1 + y.y2 * (1 - y.y3)⟩
/-- Explicit inverse of `Φ_{σθ₂}`. -/
def Phi2inv (y : H) : H := ⟨(y.y4 - 1) * y.y3 + y.y5 - y.y6, y.y2 - 1, -y.y5, y.y4 - 1, y.y3,
  y.y1 + (y.y4 - 1) * (-y.y5) - y.y3 - y.y5⟩

lemma Phi3_inv (y : H) : Phi3 (Phi3inv y) = y := by
  ext <;> simp [Phi3_apply, Phi3inv] <;> ring
lemma Phi1_inv (y : H) : Phi1 (Phi1inv y) = y := by
  ext <;> simp [Phi1_apply, Phi1inv] <;> ring
lemma Phi2_inv (y : H) : Phi2 (Phi2inv y) = y := by
  ext <;> simp [Phi2_apply, Phi2inv] <;> ring

lemma image_of_inv {φ : Equiv.Perm H} {ψ : H → H} {P Q : Set H} (hψ : ∀ y, φ (ψ y) = y)
    (h : ∀ x ∈ P, φ x ∈ Q) (h' : ∀ y ∈ Q, ψ y ∈ P) : φ '' P = Q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact h x hx
  · intro hy; exact ⟨ψ y, h' y hy, hψ y⟩

/-- Proof of the lemma on the planes: `Φ_{σθ₃}` maps the plane `(a,b,c)` of the family `σ` onto the plane
with labels `(a+1, b+1, c+1-a-b)` of the family `σθ₃`. -/
theorem Phi3_image (a b c : ℤ) :
    Phi3 '' plane F0 a b c = plane F3 (a + 1) (b + 1) (c + 1 - a - b) := by
  refine image_of_inv Phi3_inv ?_ ?_
  · rintro x ⟨h4, h5, h6⟩
    rw [Phi3_apply]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linear_combination h6 - x.y3 * h4 - x.y2 * h5
  · rintro y ⟨h2, h3, h6⟩
    push_cast at h2 h3 h6
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Phi3inv]
    · linarith
    · linarith
    · linear_combination h6 + (1 - y.y5) * h2 + (1 - y.y4) * h3

/-- `Φ_{σθ₁}` maps the plane `(a,b,c)` of `σ` onto the plane `(a, 1-b, c-a)` of `σθ₁`. -/
theorem Phi1_image (a b c : ℤ) :
    Phi1 '' plane F0 a b c = plane F1 a (1 - b) (c - a) := by
  refine image_of_inv Phi1_inv ?_ ?_
  · rintro x ⟨h4, h5, h6⟩
    rw [Phi1_apply]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linear_combination h6 - x.y3 * h4
  · rintro y ⟨h2, h5, h1⟩
    push_cast at h2 h5 h1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Phi1inv]
    · linarith
    · linarith
    · linear_combination h1 + (1 - y.y3) * h2

/-- `Φ_{σθ₂}` maps the plane `(a,b,c)` of `σ` onto the plane `(b, a+1, c+b)` of `σθ₂`. -/
theorem Phi2_image (a b c : ℤ) :
    Phi2 '' plane F0 a b c = plane F2 b (a + 1) (c + b) := by
  refine image_of_inv Phi2_inv ?_ ?_
  · rintro x ⟨h4, h5, h6⟩
    rw [Phi2_apply]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linear_combination h6 - x.y3 * h4 + h5
  · rintro y ⟨h3, h4, h1⟩
    push_cast at h3 h4 h1
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Phi2inv]
    · linarith
    · linarith
    · linear_combination h1 - y.y5 * h4 - h3

/-- Lemma on the planes, (a): `Φ_F` maps the planes of the family `σ` bijectively onto the planes of
the family `F`. The image under `Φ_F` of the set of planes of `σ` (labels with the parities of the
table) is exactly the set of planes of `F` (labels with the parities of the table); `Φ_F` is a
bijection of `H`, so the induced map on subsets is injective. -/
theorem lem_planes_a (F : Fam) :
    (fun P : Set H => Phi F '' P) '' {P | ∃ a b c : ℤ, F0.par a b c ∧ P = plane F0 a b c} =
      {P | ∃ a b c : ℤ, F.par a b c ∧ P = plane F a b c} := by
  ext P
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  cases F
  · constructor
    · rintro ⟨Q, ⟨a, b, c, h, rfl⟩, rfl⟩
      exact ⟨a, b, c, h, by simp [Phi]⟩
    · rintro ⟨a, b, c, h, rfl⟩
      exact ⟨_, ⟨a, b, c, h, rfl⟩, by simp [Phi]⟩
  · constructor
    · rintro ⟨Q, ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩, rfl⟩
      exact ⟨a + 1, b + 1, c + 1 - a - b, ⟨by omega, by omega, by omega⟩, by simpa [Phi] using Phi3_image a b c⟩
    · rintro ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩
      exact ⟨_, ⟨a - 1, b - 1, c - 1 + (a - 1) + (b - 1), ⟨by omega, by omega, by omega⟩, rfl⟩,
        by
          have h := Phi3_image (a - 1) (b - 1) (c - 1 + (a - 1) + (b - 1))
          have e1 : a - 1 + 1 = a := by ring
          have e2 : b - 1 + 1 = b := by ring
          have e3 : c - 1 + (a - 1) + (b - 1) + 1 - (a - 1) - (b - 1) = c := by ring
          rw [e1, e2, e3] at h
          simpa [Phi] using h⟩
  · constructor
    · rintro ⟨Q, ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩, rfl⟩
      exact ⟨a, 1 - b, c - a, ⟨by omega, by omega, by omega⟩, by simpa [Phi] using Phi1_image a b c⟩
    · rintro ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩
      exact ⟨_, ⟨a, 1 - b, c + a, ⟨by omega, by omega, by omega⟩, rfl⟩,
        by
          have h := Phi1_image a (1 - b) (c + a)
          have e1 : 1 - (1 - b) = b := by ring
          have e2 : c + a - a = c := by ring
          rw [e1, e2] at h
          simpa [Phi] using h⟩
  · constructor
    · rintro ⟨Q, ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩, rfl⟩
      exact ⟨b, a + 1, c + b, ⟨by omega, by omega, by omega⟩, by simpa [Phi] using Phi2_image a b c⟩
    · rintro ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩
      exact ⟨_, ⟨b - 1, a, c - a, ⟨by omega, by omega, by omega⟩, rfl⟩,
        by
          have h := Phi2_image (b - 1) a (c - a)
          have e1 : b - 1 + 1 = b := by ring
          have e2 : c - a + a = c := by ring
          rw [e1, e2] at h
          simpa [Phi] using h⟩

end EinsteinSmallDiameter.Nil
