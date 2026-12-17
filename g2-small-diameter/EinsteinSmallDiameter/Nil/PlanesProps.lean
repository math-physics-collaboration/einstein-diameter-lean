import EinsteinSmallDiameter.Nil.Planes

/-!
# The lemma on the planes: the table, disjointness (c), and the action of `Γ`, `Π` (d)
-/

namespace EinsteinSmallDiameter.Nil

open H Ix Fam

/-- Lemma on the planes (table): the fixed point sets in `H` of the elements of `Π̂ ∖ Π` are the
three-dimensional submanifolds of the following table, called planes, where `a,b,c` run through the
integers with the stated parities.  Formalised as the two inclusions: (i) every fixed point set of
an element of `Π̂ ∖ Π` that is nonempty is a plane of the table with labels of the stated
parities; (ii) every plane of the table with labels of the stated parities is such a fixed point
set.  (The qualification "nonempty" is needed: some elements of `Π̂ ∖ Π` have no fixed point, see
`exists_fixed_point_free_high`.)
(The "three-dimensional submanifold" part is not formalised.) -/
theorem lem_planes_table :
    (∀ τ ∈ Pihat, τ ∉ Pi → (Fix τ).Nonempty →
      ∃ (F : Fam) (a b c : ℤ), F.par a b c ∧ Fix τ = plane F a b c) ∧
    (∀ (F : Fam) (a b c : ℤ), F.par a b c →
      ∃ τ ∈ Pihat, τ ∉ Pi ∧ Fix τ = plane F a b c) := by
  constructor
  · intro τ hτ hτ' hne
    obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hτ
    have hk : k.low = false := by
      by_contra h
      have h' : k.low = true := by simpa using h
      exact hτ' (AsetPi_subset_Pi ⟨γ, hγ, k, h', rfl⟩)
    obtain ⟨a, b, c, hp, he⟩ := fix_LQ hγ hk hne
    exact ⟨_, a, b, c, hp, he⟩
  · intro F a b c hp
    obtain ⟨γ, hγ, he⟩ := fix_LQ_surj F a b c hp
    have hk : (F.ix).low = false := by cases F <;> rfl
    obtain ⟨h1, h2⟩ := LQ_mem_high hγ hk
    exact ⟨_, h1, h2, he⟩

/-- Some elements of `Π̂ ∖ Π` have no fixed point (so the table of the lemma on the planes describes the
*nonempty* fixed point sets): `L_{(4,0,0,0,0,0)} ∘ g_σ`. -/
theorem exists_fixed_point_free_high :
    ∃ τ ∈ Pihat, τ ∉ Pi ∧ Fix τ = ∅ := by
  have hγ : gam 2 0 0 0 0 0 ∈ Gamma := gam_mem (by omega) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := LQ_mem_high hγ (k := i4) rfl
  refine ⟨_, h1, h2, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨_, _, h⟩ := fix_i4 (u := 2) (v := 0) (m := 0) (n := 0) (p := 0) (r := 0) ⟨y, hy⟩
  simp at h

/-! ### (c) The planes are pairwise disjoint -/

lemma inj_F0 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F0 a b c) (h' : y ∈ plane F0 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  exact ⟨by exact_mod_cast (by linarith : (a : ℝ) = a'), by exact_mod_cast (by linarith : (b : ℝ) = b'),
    by exact_mod_cast (by linarith : (c : ℝ) = c')⟩

lemma inj_F3 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F3 a b c) (h' : y ∈ plane F3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have ea : a = a' := by exact_mod_cast (by linarith : (a : ℝ) = a')
  have eb : b = b' := by exact_mod_cast (by linarith : (b : ℝ) = b')
  subst ea eb
  exact ⟨rfl, rfl, by exact_mod_cast (by linarith : (c : ℝ) = c')⟩

lemma inj_F1 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F1 a b c) (h' : y ∈ plane F1 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have ea : a = a' := by exact_mod_cast (by linarith : (a : ℝ) = a')
  have eb : b = b' := by exact_mod_cast (by linarith : (b : ℝ) = b')
  subst ea eb
  exact ⟨rfl, rfl, by exact_mod_cast (by linarith : (c : ℝ) = c')⟩

lemma inj_F2 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F2 a b c) (h' : y ∈ plane F2 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have ea : a = a' := by exact_mod_cast (by linarith : (a : ℝ) = a')
  have eb : b = b' := by exact_mod_cast (by linarith : (b : ℝ) = b')
  subst ea eb
  exact ⟨rfl, rfl, by exact_mod_cast (by linarith : (c : ℝ) = c')⟩

/-- Proof of (c): a plane of `σ` and a plane of `σθ₃` cannot meet: "`c = y⁶ = c' + a'b + b'a`,
impossible since the left-hand side is even and the right-hand side odd". -/
lemma cross03 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F0 a b c) (h' : y ∈ plane F3 a' b' c')
    (p : F0.par a b c) (p' : F3.par a' b' c') : False := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain ⟨pa, pb, pc⟩ := p
  obtain ⟨pa', pb', pc'⟩ := p'
  rw [h1, h2, h3] at h3'
  have e : c = c' + a' * b + b' * a := by
    have : (c : ℝ) = c' + a' * b + b' * a := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
  have : c = c' + 2 * (a' * t) + 2 * (b' * s) := by rw [e, hs, ht]; ring
  omega

lemma cross01 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F0 a b c) (h' : y ∈ plane F1 a' b' c')
    (p : F0.par a b c) (p' : F1.par a' b' c') : False := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain ⟨pa, pb, pc⟩ := p
  obtain ⟨pa', pb', pc'⟩ := p'
  have : b = b' := by exact_mod_cast (by linarith : (b : ℝ) = b')
  omega

lemma cross02 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F0 a b c) (h' : y ∈ plane F2 a' b' c')
    (p : F0.par a b c) (p' : F2.par a' b' c') : False := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain ⟨pa, pb, pc⟩ := p
  obtain ⟨pa', pb', pc'⟩ := p'
  have : a = b' := by exact_mod_cast (by linarith : (a : ℝ) = b')
  omega

lemma cross31 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F3 a b c) (h' : y ∈ plane F1 a' b' c')
    (p : F3.par a b c) (p' : F1.par a' b' c') : False := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain ⟨pa, pb, pc⟩ := p
  obtain ⟨pa', pb', pc'⟩ := p'
  have : a = a' := by exact_mod_cast (by linarith : (a : ℝ) = a')
  omega

lemma cross32 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F3 a b c) (h' : y ∈ plane F2 a' b' c')
    (p : F3.par a b c) (p' : F2.par a' b' c') : False := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain ⟨pa, pb, pc⟩ := p
  obtain ⟨pa', pb', pc'⟩ := p'
  have : b = a' := by exact_mod_cast (by linarith : (b : ℝ) = a')
  omega

/-- Proof of (c): planes of `σθ₁` and `σθ₂` cannot meet: "`y¹ = c + aa'`, which is even, and
`y¹ = c' + b'b`, which is odd". -/
lemma cross12 {y : H} {a b c a' b' c' : ℤ} (h : y ∈ plane F1 a b c) (h' : y ∈ plane F2 a' b' c')
    (p : F1.par a b c) (p' : F2.par a' b' c') : False := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  obtain ⟨pa, pb, pc⟩ := p
  obtain ⟨pa', pb', pc'⟩ := p'
  rw [h1'] at h3
  rw [h2] at h3'
  have e : c + a * a' = c' + b' * b := by
    have : (c : ℝ) + a * a' = c' + b' * b := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, b' = 2 * t + 1 := ⟨b' / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, b = 2 * w + 1 := ⟨b / 2, by omega⟩
  have : c + 2 * (s * a') = c' + (2 * (2 * (t * w) + t + w) + 1) := by
    rw [hs, ht, hw] at e; linear_combination e
  omega

/-- Lemma on the planes, (c): the planes are pairwise disjoint. Two planes of the table (labels with
the stated parities) with different `(family, a, b, c)` are disjoint. -/
theorem lem_planes_c {F F' : Fam} {a b c a' b' c' : ℤ} (hp : F.par a b c) (hp' : F'.par a' b' c')
    (hne : ¬ (F = F' ∧ a = a' ∧ b = b' ∧ c = c')) :
    Disjoint (plane F a b c) (plane F' a' b' c') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  cases F <;> cases F'
  · exact hne ⟨rfl, inj_F0 hy hy'⟩
  · exact cross03 hy hy' hp hp'
  · exact cross01 hy hy' hp hp'
  · exact cross02 hy hy' hp hp'
  · exact cross03 hy' hy hp' hp
  · exact hne ⟨rfl, inj_F3 hy hy'⟩
  · exact cross31 hy hy' hp hp'
  · exact cross32 hy hy' hp hp'
  · exact cross01 hy' hy hp' hp
  · exact cross31 hy' hy hp' hp
  · exact hne ⟨rfl, inj_F1 hy hy'⟩
  · exact cross12 hy hy' hp hp'
  · exact cross02 hy' hy hp' hp
  · exact cross32 hy' hy hp' hp
  · exact cross12 hy' hy hp' hp
  · exact hne ⟨rfl, inj_F2 hy hy'⟩


/-! ### (d) `Γ` is transitive on the planes of each family; `Π` preserves each family -/

lemma gam_inv (u v m n p r : ℤ) : (gam u v m n p r)⁻¹ =
    gam (-u + 2 * (m * p) + 2 * (n * r)) (-v + 2 * (m * r) + 2 * (p * n)) (-m) (-n) (-p) (-r) := by
  ext <;> simp [gam] <;> ring

/-- Proof of (d): `L_γ` maps the plane `(a,b,c)` of the family `σ` to the plane with labels
`(a+γ⁴, b+γ⁵, c+γ⁶+γ²b+γ³a)`. -/
lemma mapF0 {u v m n p r a b c A B C : ℤ} {x : H} (hx : x ∈ plane F0 a b c)
    (hA : A = a + 2 * n) (hB : B = b + 2 * r) (hC : C = c + 2 * v + 2 * (m * b) + 2 * (p * a)) :
    gam u v m n p r * x ∈ plane F0 A B C := by
  obtain ⟨h4, h5, h6⟩ := hx
  subst hA hB hC
  refine ⟨?_, ?_, ?_⟩ <;> simp [gam] <;> push_cast <;> [linarith; linarith; skip]
  rw [h4, h5, h6]; ring

lemma mapF3 {u v m n p r a b c A B C : ℤ} {x : H} (hx : x ∈ plane F3 a b c)
    (hA : A = a + 2 * m) (hB : B = b + 2 * p)
    (hC : C = c + 2 * v - (a + 2 * m) * (2 * r) - (b + 2 * p) * (2 * n)) :
    gam u v m n p r * x ∈ plane F3 A B C := by
  obtain ⟨h2, h3, h6⟩ := hx
  subst hA hB hC
  refine ⟨?_, ?_, ?_⟩ <;> simp [gam] <;> push_cast <;> [linarith; linarith; skip]
  linear_combination h6

lemma mapF1 {u v m n p r a b c A B C : ℤ} {x : H} (hx : x ∈ plane F1 a b c)
    (hA : A = a + 2 * m) (hB : B = b + 2 * r)
    (hC : C = c + 2 * u + 2 * (n * b) - (a + 2 * m) * (2 * p)) :
    gam u v m n p r * x ∈ plane F1 A B C := by
  obtain ⟨h2, h5, h1⟩ := hx
  subst hA hB hC
  refine ⟨?_, ?_, ?_⟩ <;> simp [gam] <;> push_cast <;> [linarith; linarith; skip]
  linear_combination h1 + 2 * n * h5

lemma mapF2 {u v m n p r a b c A B C : ℤ} {x : H} (hx : x ∈ plane F2 a b c)
    (hA : A = a + 2 * p) (hB : B = b + 2 * n)
    (hC : C = c + 2 * u + 2 * (m * a) - (b + 2 * n) * (2 * r)) :
    gam u v m n p r * x ∈ plane F2 A B C := by
  obtain ⟨h3, h4, h1⟩ := hx
  subst hA hB hC
  refine ⟨?_, ?_, ?_⟩ <;> simp [gam] <;> push_cast <;> [linarith; linarith; skip]
  linear_combination h1 + 2 * m * h3


lemma L_image_eq {γ : H} {P Q : Set H} (h : ∀ x ∈ P, γ * x ∈ Q) (h' : ∀ y ∈ Q, γ⁻¹ * y ∈ P) :
    L γ '' P = Q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact h x hx
  · intro hy; exact ⟨γ⁻¹ * y, h' y hy, by simp⟩

/-- Lemma on the planes, (d), the part of the proof for the family `σ` (and the analogous
computations for the other families): for two planes of the same family there is `γ ∈ Γ` with
`L_γ(P) = P'`. -/
theorem lem_planes_d_transitive {F : Fam} {a b c a' b' c' : ℤ} (hp : F.par a b c)
    (hp' : F.par a' b' c') : ∃ γ ∈ Gamma, L γ '' plane F a b c = plane F a' b' c' := by
  cases F <;> simp only [Fam.par] at hp hp'
  · obtain ⟨i, rfl⟩ : ∃ i, a' = a + 2 * i := ⟨(a' - a) / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b' = b + 2 * j := ⟨(b' - b) / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, c' = c + 2 * k := ⟨(c' - c) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, v = k - i * b - j * a := ⟨_, rfl⟩
    refine ⟨gam v v i i j j, gam_mem (by omega) (by omega) (by omega), L_image_eq ?_ ?_⟩
    · intro x hx; exact mapF0 hx rfl rfl (by rw [hv]; ring)
    · intro y hy; rw [gam_inv]
      exact mapF0 (a := a + 2 * i) (b := b + 2 * j) (c := c + 2 * k) hy (by ring) (by ring)
        (by rw [hv]; ring)
  · obtain ⟨i, rfl⟩ : ∃ i, a' = a + 2 * i := ⟨(a' - a) / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b' = b + 2 * j := ⟨(b' - b) / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, c' = c + 2 * k := ⟨(c' - c) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, v = k + (a + 2 * i) * j + (b + 2 * j) * i := ⟨_, rfl⟩
    refine ⟨gam v v i i j j, gam_mem (by omega) (by omega) (by omega), L_image_eq ?_ ?_⟩
    · intro x hx; exact mapF3 hx rfl rfl (by rw [hv]; ring)
    · intro y hy; rw [gam_inv]
      exact mapF3 (a := a + 2 * i) (b := b + 2 * j) (c := c + 2 * k) hy (by ring) (by ring)
        (by rw [hv]; ring)
  · obtain ⟨i, rfl⟩ : ∃ i, a' = a + 2 * i := ⟨(a' - a) / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b' = b + 2 * j := ⟨(b' - b) / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, c' = c + 2 * k := ⟨(c' - c) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, v = k - i * b + (a + 2 * i) * j := ⟨_, rfl⟩
    refine ⟨gam v v i i j j, gam_mem (by omega) (by omega) (by omega), L_image_eq ?_ ?_⟩
    · intro x hx; exact mapF1 hx rfl rfl (by rw [hv]; ring)
    · intro y hy; rw [gam_inv]
      exact mapF1 (a := a + 2 * i) (b := b + 2 * j) (c := c + 2 * k) hy (by ring) (by ring)
        (by rw [hv]; ring)
  · obtain ⟨i, rfl⟩ : ∃ i, a' = a + 2 * i := ⟨(a' - a) / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b' = b + 2 * j := ⟨(b' - b) / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, c' = c + 2 * k := ⟨(c' - c) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, v = k - j * a + (b + 2 * j) * i := ⟨_, rfl⟩
    refine ⟨gam v v j j i i, gam_mem (by omega) (by omega) (by omega), L_image_eq ?_ ?_⟩
    · intro x hx; exact mapF2 hx rfl rfl (by rw [hv]; ring)
    · intro y hy; rw [gam_inv]
      exact mapF2 (a := a + 2 * i) (b := b + 2 * j) (c := c + 2 * k) hy (by ring) (by ring)
        (by rw [hv]; ring)


lemma plane_nonempty (F : Fam) (a b c : ℤ) : (plane F a b c).Nonempty := by
  cases F
  · exact ⟨⟨0, 0, 0, a, b, c⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨0, a, b, 0, 0, c⟩, rfl, rfl, by simp⟩
  · exact ⟨⟨c, a, 0, 0, b, 0⟩, rfl, rfl, by simp⟩
  · exact ⟨⟨c, 0, a, b, 0, 0⟩, rfl, rfl, by simp⟩

/-- The image of the fixed point set of `τ` under `π` is the fixed point set of `π τ π⁻¹`. -/
lemma image_Fix (π τ : Equiv.Perm H) : π '' Fix τ = Fix (π * τ * π⁻¹) := by
  ext y
  simp only [Fix, Set.mem_image, Set.mem_ofPred_eq, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [hx]
  · intro hy
    refine ⟨π⁻¹ y, ?_, by simp⟩
    have := congrArg π.symm hy
    simpa using this

lemma linSign_conj {π τ : Equiv.Perm H} (hπ : π ∈ Pihat) (hτ : τ ∈ Pihat) :
    linSign (π * τ * π⁻¹) = linSign τ := by
  have h : linHom (⟨π, hπ⟩ * ⟨τ, hτ⟩ * ⟨π, hπ⟩⁻¹) = linHom ⟨τ, hτ⟩ := by
    rw [map_mul, map_mul, mul_comm (linHom ⟨π, hπ⟩), mul_assoc, ← map_mul]
    simp
  exact h

/-- Lemma on the planes, (d): `Π` preserves each family. For `π ∈ Π` the image `π(P)` of a plane `P`
of the family `F` is a plane of the same family `F` (with labels of the stated parities). -/
theorem lem_planes_d_Pi {π : Equiv.Perm H} (hπ : π ∈ Pi) {F : Fam} {a b c : ℤ} (hp : F.par a b c) :
    ∃ a' b' c' : ℤ, F.par a' b' c' ∧ π '' plane F a b c = plane F a' b' c' := by
  obtain ⟨γ, hγ, he⟩ := fix_LQ_surj F a b c hp
  have hk : (F.ix).low = false := by cases F <;> rfl
  obtain ⟨hτ, hτ'⟩ := LQ_mem_high hγ hk
  have hπ' : π ∈ Pihat := Pi_le_Pihat hπ
  set τ := L γ * Q F.ix with hτdef
  set τ' := π * τ * π⁻¹ with hτ'def
  have hτ'mem : τ' ∈ Pihat := mul_mem (mul_mem hπ' hτ) (inv_mem hπ')
  have hτ'nPi : τ' ∉ Pi := by
    intro h
    apply hτ'
    have : τ = π⁻¹ * τ' * π := by simp [hτ'def, mul_assoc]
    rw [this]
    exact mul_mem (mul_mem (inv_mem hπ) h) hπ
  have hfix : π '' plane F a b c = Fix τ' := by rw [← he, image_Fix]
  have hne : (Fix τ').Nonempty := by
    rw [← hfix]; exact (plane_nonempty F a b c).image _
  obtain ⟨γ', hγ', k', hτ'eq⟩ := Pihat_subset_Aset hτ'mem
  have hk' : k' = F.ix := by
    apply sg_injective
    rw [← linSign_LQ γ' k', ← hτ'eq, hτ'def, linSign_conj hπ' hτ, hτdef, linSign_LQ]
  subst hk'
  rw [hτ'eq] at hne hfix
  obtain ⟨a', b', c', hp', he'⟩ := fix_LQ hγ' hk hne
  have hF : Fam.ofIx F.ix = F := by cases F <;> rfl
  rw [hF] at hp' he'
  exact ⟨a', b', c', hp', hfix.trans he'⟩

end EinsteinSmallDiameter.Nil
