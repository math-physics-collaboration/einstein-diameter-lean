import EinsteinSmallDiameter.Nil.Transport

/-!
# The affine transport lemma: `Φ_F` normalise `Γ`, `Π`, `Π̂`

Conjugation of the generators by `Φ_F` and `Φ_F⁻¹` (finitely many substitutions in the group law).
-/

namespace EinsteinSmallDiameter.Nil

open H Ix Fam

theorem Phi3_theta1 : Phi3 * theta1 = (L (gam (-5) 1 1 1 (-1) (-1)) * Q i1) * Phi3 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi3, A3, q3, theta1, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi3_theta1' : theta1 * Phi3 = Phi3 * (L (gam (-3) (-1) 1 (-1) (-1) 1) * Q i1) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi3, A3, q3, theta1, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi3 theta1: k=i1 / i1

theorem Phi3_theta2 : Phi3 * theta2 = (L (gam (-1) 1 (-1) (-1) 1 1) * Q i2) * Phi3 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi3, A3, q3, theta2, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi3_theta2' : theta2 * Phi3 = Phi3 * (L (gam 1 (-1) (-1) 1 1 (-1)) * Q i2) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi3, A3, q3, theta2, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi3 theta2: k=i2 / i2

theorem Phi3_sigma : Phi3 * sigma = (L (gam (-3) 1 2 0 0 0) * Q i7) * Phi3 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi3, A3, q3, sigma, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi3_sigma' : sigma * Phi3 = Phi3 * (L (gam (-3) (-1) 2 0 0 0) * Q i7) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi3, A3, q3, sigma, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi3 sigma: k=i7 / i7

theorem Phi1_theta1 : Phi1 * theta1 = (L (gam 0 0 0 0 (-2) 0) * Q i1) * Phi1 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi1, A1, q1, theta1, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi1_theta1' : theta1 * Phi1 = Phi1 * (L (gam 0 0 0 0 (-2) 0) * Q i1) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi1, A1, q1, theta1, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi1 theta1: k=i1 / i1

theorem Phi1_theta2 : Phi1 * theta2 = (L (gam (-1) (-1) (-1) (-1) 1 1) * Q i2) * Phi1 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi1, A1, q1, theta2, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi1_theta2' : theta2 * Phi1 = Phi1 * (L (gam 1 1 (-1) 1 1 1) * Q i2) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi1, A1, q1, theta2, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi1 theta2: k=i2 / i2

theorem Phi1_sigma : Phi1 * sigma = (L (gam 0 0 0 0 (-1) 1) * Q i5) * Phi1 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi1, A1, q1, sigma, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi1_sigma' : sigma * Phi1 = Phi1 * (L (gam 0 0 0 0 (-1) 1) * Q i5) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi1, A1, q1, sigma, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi1 sigma: k=i5 / i5

theorem Phi2_theta1 : Phi2 * theta1 = (L (gam (-3) (-1) 1 1 (-1) (-1)) * Q i1) * Phi2 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi2, A2, q2, theta1, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi2_theta1' : theta1 * Phi2 = Phi2 * (L (gam 1 (-1) (-1) (-1) (-1) 1) * Q i1) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi2, A2, q2, theta1, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi2 theta1: k=i1 / i1

theorem Phi2_theta2 : Phi2 * theta2 = (L (gam 0 0 0 0 0 0) * Q i2) * Phi2 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi2, A2, q2, theta2, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi2_theta2' : theta2 * Phi2 = Phi2 * (L (gam 0 0 0 0 0 0) * Q i2) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi2, A2, q2, theta2, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi2 theta2: k=i2 / i2

theorem Phi2_sigma : Phi2 * sigma = (L (gam 0 0 (-1) 1 0 0) * Q i6) * Phi2 := by
  apply Equiv.ext; intro y; ext <;> simp [Phi2, A2, q2, sigma, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

theorem Phi2_sigma' : sigma * Phi2 = Phi2 * (L (gam 0 0 (-1) (-1) 0 0) * Q i6) := by
  apply Equiv.ext; intro y; ext <;> simp [Phi2, A2, q2, sigma, Q, sv, gA, gam, sv1, sv2, sv3, sigma] <;> ring

-- Phi2 sigma: k=i6 / i6


/-! ### `Γ` is normalised by `Φ_F` -/

/-- Conjugation by an element `q` with integer abelian coordinates preserves `Γ`
(`q x q⁻¹ = x` up to central terms: `y¹ += q²x³+q⁴x⁵-x²q³-x⁴q⁵`, `y⁶ += q²x⁵+q³x⁴-x²q⁵-x³q⁴`). -/
lemma conjq_mem {q : H} (Q2 Q3 Q4 Q5 : ℤ) (h2 : q.y2 = Q2) (h3 : q.y3 = Q3) (h4 : q.y4 = Q4)
    (h5 : q.y5 = Q5) {x : H} (hx : x ∈ Gamma) : q * x * q⁻¹ ∈ Gamma := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h1', h1''⟩ := hx
  have : q * gam u v m n p r * q⁻¹ = gam (u + Q2 * p + Q4 * r - Q3 * m - Q5 * n)
      (v + Q2 * r + Q3 * n - Q5 * m - Q4 * p) m n p r := by
    ext <;> simp [gam, h2, h3, h4, h5] <;> ring
  rw [this]
  obtain ⟨a, ha⟩ : ∃ a, p = r + 2 * a := ⟨(p - r) / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, m = n + 2 * b := ⟨(m - n) / 2, by omega⟩
  have key : (u + Q2 * p + Q4 * r - Q3 * m - Q5 * n) - (v + Q2 * r + Q3 * n - Q5 * m - Q4 * p) =
      (u - v) + 2 * (Q2 * a + Q4 * (r + a) - Q3 * (n + b) + Q5 * b) := by
    subst ha hb; ring
  exact gam_mem (by omega) (by omega) (by omega)

lemma A3_symm_apply (z : H) : A3.symm z = ⟨z.y1, -z.y4, -z.y5, z.y2, z.y3, z.y6 - z.y5 * z.y2 - z.y4 * z.y3⟩ := rfl
lemma A1_symm_apply (z : H) : A1.symm z = ⟨z.y4 * z.y3 - z.y6, -z.y4, -z.y3, z.y2, -z.y5, z.y1 - z.y2 * z.y3⟩ := rfl
lemma A2_symm_apply (z : H) : A2.symm z = ⟨z.y4 * z.y3 - z.y6, z.y2, -z.y5, z.y4, z.y3, z.y1 - z.y4 * z.y5⟩ := rfl

lemma A3_mem {x : H} (hx : x ∈ Gamma) : A3 x ∈ Gamma := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hx
  have : A3 (gam u v m n p r) = gam u (v - 2 * (p * n) - 2 * (m * r)) n (-m) r (-p) := by
    ext <;> simp [A3, gam] <;> ring
  rw [this]; exact gam_mem (by omega) (by omega) (by omega)

lemma A3_symm_mem {x : H} (hx : x ∈ Gamma) : A3.symm x ∈ Gamma := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hx
  have : A3.symm (gam u v m n p r) = gam u (v - 2 * (r * m) - 2 * (n * p)) (-n) m (-r) p := by
    rw [A3_symm_apply]; ext <;> simp [gam] <;> ring
  rw [this]; exact gam_mem (by omega) (by omega) (by omega)

lemma A1_mem {x : H} (hx : x ∈ Gamma) : A1 x ∈ Gamma := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hx
  have : A1 (gam u v m n p r) = gam (v - 2 * (p * n)) (-u + 2 * (m * p)) n (-m) (-p) (-r) := by
    ext <;> simp [A1, gam] <;> ring
  rw [this]; exact gam_mem (by omega) (by omega) (by omega)

lemma A1_symm_mem {x : H} (hx : x ∈ Gamma) : A1.symm x ∈ Gamma := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hx
  have : A1.symm (gam u v m n p r) = gam (2 * (n * p) - v) (u - 2 * (m * p)) (-n) m (-p) (-r) := by
    rw [A1_symm_apply]; ext <;> simp [gam] <;> ring
  rw [this]; exact gam_mem (by omega) (by omega) (by omega)

lemma A2_mem {x : H} (hx : x ∈ Gamma) : A2 x ∈ Gamma := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hx
  have : A2 (gam u v m n p r) = gam (v - 2 * (p * n)) (2 * (n * r) - u) m n r (-p) := by
    ext <;> simp [A2, gam] <;> ring
  rw [this]; exact gam_mem (by omega) (by omega) (by omega)

lemma A2_symm_mem {x : H} (hx : x ∈ Gamma) : A2.symm x ∈ Gamma := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hx
  have : A2.symm (gam u v m n p r) = gam (2 * (n * p) - v) (u - 2 * (n * r)) m n (-r) p := by
    rw [A2_symm_apply]; ext <;> simp [gam] <;> ring
  rw [this]; exact gam_mem (by omega) (by omega) (by omega)

/-- Generic: `Φ = L_q ∘ A` conjugates `L_γ` to `L_{q A(γ) q⁻¹}`. -/
lemma Phi_mul_L (q : H) (A : H ≃* H) (γ : H) :
    (L q * ofAut A) * L γ = L (q * A γ * q⁻¹) * (L q * ofAut A) :=
  Equiv.ext fun y => by simp [map_mul, mul_assoc]

lemma L_mul_Phi (q : H) (A : H ≃* H) (γ : H) :
    L γ * (L q * ofAut A) = (L q * ofAut A) * L (A.symm (q⁻¹ * γ * q)) :=
  Equiv.ext fun y => by simp [map_mul, mul_assoc]

/-- Generic conjugation of `Γ` by `Φ = L_q ∘ A` (both directions). -/
lemma Phi_normalises_Gamma (q : H) (A : H ≃* H) (hA : ∀ x ∈ Gamma, A x ∈ Gamma)
    (hAs : ∀ x ∈ Gamma, A.symm x ∈ Gamma) (Q2 Q3 Q4 Q5 : ℤ) (h2 : q.y2 = Q2) (h3 : q.y3 = Q3)
    (h4 : q.y4 = Q4) (h5 : q.y5 = Q5) :
    ∀ π ∈ GammaP, (L q * ofAut A) * π * (L q * ofAut A)⁻¹ ∈ GammaP ∧
      (L q * ofAut A)⁻¹ * π * (L q * ofAut A) ∈ GammaP := by
  intro π hπ
  obtain ⟨γ, hγ, rfl⟩ := (mem_GammaP_iff π).mp hπ
  constructor
  · rw [Phi_mul_L]
    have : L (q * A γ * q⁻¹) * (L q * ofAut A) * (L q * ofAut A)⁻¹ = L (q * A γ * q⁻¹) := by group
    rw [this]
    exact L_mem_GammaP (conjq_mem Q2 Q3 Q4 Q5 h2 h3 h4 h5 (hA γ hγ))
  · have e := L_mul_Phi q A γ
    have : (L q * ofAut A)⁻¹ * L γ * (L q * ofAut A) = L (A.symm (q⁻¹ * γ * q)) := by
      rw [mul_assoc, e]; group
    rw [this]
    refine L_mem_GammaP (hAs _ ?_)
    have hq : (q⁻¹).y2 = ((-Q2 : ℤ) : ℝ) := by simp [h2]
    have hq3 : (q⁻¹).y3 = ((-Q3 : ℤ) : ℝ) := by simp [h3]
    have hq4 : (q⁻¹).y4 = ((-Q4 : ℤ) : ℝ) := by simp [h4]
    have hq5 : (q⁻¹).y5 = ((-Q5 : ℤ) : ℝ) := by simp [h5]
    simpa using conjq_mem (q := q⁻¹) _ _ _ _ hq hq3 hq4 hq5 hγ


lemma normalises_closure (Φ : Equiv.Perm H) (S : Subgroup (Equiv.Perm H)) (gens : Set (Equiv.Perm H))
    (hS : S = Subgroup.closure gens) (h1 : ∀ g ∈ gens, Φ * g * Φ⁻¹ ∈ S)
    (h2 : ∀ g ∈ gens, Φ⁻¹ * g * Φ ∈ S) :
    ∀ π ∈ S, Φ * π * Φ⁻¹ ∈ S ∧ Φ⁻¹ * π * Φ ∈ S := by
  subst hS
  have k1 : Subgroup.closure gens ≤
      (Subgroup.closure gens).comap (MulAut.conj Φ).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro g hg
    simpa using h1 g hg
  have k2 : Subgroup.closure gens ≤
      (Subgroup.closure gens).comap (MulAut.conj Φ⁻¹).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro g hg
    simpa using h2 g hg
  intro π hπ
  exact ⟨by simpa using k1 hπ, by simpa using k2 hπ⟩

lemma conj_gen_mem {Φ g X : Equiv.Perm H} {S : Subgroup (Equiv.Perm H)} (h : Φ * g = X * Φ)
    (hX : X ∈ S) : Φ * g * Φ⁻¹ ∈ S := by
  rw [h]; simpa using hX

lemma conj_gen_mem' {Φ g X : Equiv.Perm H} {S : Subgroup (Equiv.Perm H)} (h : g * Φ = Φ * X)
    (hX : X ∈ S) : Φ⁻¹ * g * Φ ∈ S := by
  rw [mul_assoc, h]; simpa using hX

/-- Affine transport lemma: the maps `Φ_F` normalise `Γ`, `Π` and `Π̂`. For each of `Φ_{σθ₃}`,
`Φ_{σθ₁}`, `Φ_{σθ₂}` and each of the three groups `S`, conjugation by `Φ_F` and by `Φ_F⁻¹` maps `S`
into `S` (so `Φ_F S Φ_F⁻¹ = S`).  `Γ` acts by left translations. -/

theorem Phi3_normalises :
    (∀ π ∈ GammaP, Phi3 * π * Phi3⁻¹ ∈ GammaP ∧ Phi3⁻¹ * π * Phi3 ∈ GammaP) ∧
    (∀ π ∈ Pi, Phi3 * π * Phi3⁻¹ ∈ Pi ∧ Phi3⁻¹ * π * Phi3 ∈ Pi) ∧
    (∀ π ∈ Pihat, Phi3 * π * Phi3⁻¹ ∈ Pihat ∧ Phi3⁻¹ * π * Phi3 ∈ Pihat) := by
  have hG : ∀ π ∈ GammaP, Phi3 * π * Phi3⁻¹ ∈ GammaP ∧ Phi3⁻¹ * π * Phi3 ∈ GammaP :=
    Phi_normalises_Gamma q3 A3 (fun x hx => A3_mem hx) (fun x hx => A3_symm_mem hx)
      1 1 1 1 (by simp [q3]) (by simp [q3]) (by simp [q3]) (by simp [q3])
  have hP : ∀ π ∈ Pi, Phi3 * π * Phi3⁻¹ ∈ Pi ∧ Phi3⁻¹ * π * Phi3 ∈ Pi := by
    refine normalises_closure Phi3 Pi ((GammaP : Set (Equiv.Perm H)) ∪ {theta1, theta2}) rfl ?_ ?_
    · rintro g (hg | hg)
      · exact GammaP_le_Pi (hG g hg).1
      · rcases hg with rfl | rfl
        · exact conj_gen_mem Phi3_theta1 (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := (-5)) (v := 1) (m := 1) (n := 1) (p := (-1)) (r := (-1)) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
        · exact conj_gen_mem Phi3_theta2 (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := (-1)) (v := 1) (m := (-1)) (n := (-1)) (p := 1) (r := 1) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
    · rintro g (hg | hg)
      · exact GammaP_le_Pi (hG g hg).2
      · rcases hg with rfl | rfl
        · exact conj_gen_mem' Phi3_theta1' (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := (-3)) (v := (-1)) (m := 1) (n := (-1)) (p := (-1)) (r := 1) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
        · exact conj_gen_mem' Phi3_theta2' (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 1) (v := (-1)) (m := (-1)) (n := 1) (p := 1) (r := (-1)) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
  refine ⟨hG, hP, ?_⟩
  refine normalises_closure Phi3 Pihat ((Pi : Set (Equiv.Perm H)) ∪ {sigma}) rfl ?_ ?_
  · rintro g (hg | hg)
    · exact Pi_le_Pihat (hP g hg).1
    · rcases hg with rfl
      exact conj_gen_mem Phi3_sigma (mul_mem (Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := (-3)) (v := 1) (m := 2) (n := 0) (p := 0) (r := 0) (by omega) (by omega) (by omega))))) (Q_mem_Pihat i7))
  · rintro g (hg | hg)
    · exact Pi_le_Pihat (hP g hg).2
    · rcases hg with rfl
      exact conj_gen_mem' Phi3_sigma' (mul_mem (Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := (-3)) (v := (-1)) (m := 2) (n := 0) (p := 0) (r := 0) (by omega) (by omega) (by omega))))) (Q_mem_Pihat i7))


theorem Phi1_normalises :
    (∀ π ∈ GammaP, Phi1 * π * Phi1⁻¹ ∈ GammaP ∧ Phi1⁻¹ * π * Phi1 ∈ GammaP) ∧
    (∀ π ∈ Pi, Phi1 * π * Phi1⁻¹ ∈ Pi ∧ Phi1⁻¹ * π * Phi1 ∈ Pi) ∧
    (∀ π ∈ Pihat, Phi1 * π * Phi1⁻¹ ∈ Pihat ∧ Phi1⁻¹ * π * Phi1 ∈ Pihat) := by
  have hG : ∀ π ∈ GammaP, Phi1 * π * Phi1⁻¹ ∈ GammaP ∧ Phi1⁻¹ * π * Phi1 ∈ GammaP :=
    Phi_normalises_Gamma q1 A1 (fun x hx => A1_mem hx) (fun x hx => A1_symm_mem hx)
      0 1 0 1 (by simp [q1]) (by simp [q1]) (by simp [q1]) (by simp [q1])
  have hP : ∀ π ∈ Pi, Phi1 * π * Phi1⁻¹ ∈ Pi ∧ Phi1⁻¹ * π * Phi1 ∈ Pi := by
    refine normalises_closure Phi1 Pi ((GammaP : Set (Equiv.Perm H)) ∪ {theta1, theta2}) rfl ?_ ?_
    · rintro g (hg | hg)
      · exact GammaP_le_Pi (hG g hg).1
      · rcases hg with rfl | rfl
        · exact conj_gen_mem Phi1_theta1 (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := 0) (n := 0) (p := (-2)) (r := 0) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
        · exact conj_gen_mem Phi1_theta2 (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := (-1)) (v := (-1)) (m := (-1)) (n := (-1)) (p := 1) (r := 1) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
    · rintro g (hg | hg)
      · exact GammaP_le_Pi (hG g hg).2
      · rcases hg with rfl | rfl
        · exact conj_gen_mem' Phi1_theta1' (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := 0) (n := 0) (p := (-2)) (r := 0) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
        · exact conj_gen_mem' Phi1_theta2' (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 1) (v := 1) (m := (-1)) (n := 1) (p := 1) (r := 1) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
  refine ⟨hG, hP, ?_⟩
  refine normalises_closure Phi1 Pihat ((Pi : Set (Equiv.Perm H)) ∪ {sigma}) rfl ?_ ?_
  · rintro g (hg | hg)
    · exact Pi_le_Pihat (hP g hg).1
    · rcases hg with rfl
      exact conj_gen_mem Phi1_sigma (mul_mem (Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := 0) (n := 0) (p := (-1)) (r := 1) (by omega) (by omega) (by omega))))) (Q_mem_Pihat i5))
  · rintro g (hg | hg)
    · exact Pi_le_Pihat (hP g hg).2
    · rcases hg with rfl
      exact conj_gen_mem' Phi1_sigma' (mul_mem (Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := 0) (n := 0) (p := (-1)) (r := 1) (by omega) (by omega) (by omega))))) (Q_mem_Pihat i5))


theorem Phi2_normalises :
    (∀ π ∈ GammaP, Phi2 * π * Phi2⁻¹ ∈ GammaP ∧ Phi2⁻¹ * π * Phi2 ∈ GammaP) ∧
    (∀ π ∈ Pi, Phi2 * π * Phi2⁻¹ ∈ Pi ∧ Phi2⁻¹ * π * Phi2 ∈ Pi) ∧
    (∀ π ∈ Pihat, Phi2 * π * Phi2⁻¹ ∈ Pihat ∧ Phi2⁻¹ * π * Phi2 ∈ Pihat) := by
  have hG : ∀ π ∈ GammaP, Phi2 * π * Phi2⁻¹ ∈ GammaP ∧ Phi2⁻¹ * π * Phi2 ∈ GammaP :=
    Phi_normalises_Gamma q2 A2 (fun x hx => A2_mem hx) (fun x hx => A2_symm_mem hx)
      1 0 1 0 (by simp [q2]) (by simp [q2]) (by simp [q2]) (by simp [q2])
  have hP : ∀ π ∈ Pi, Phi2 * π * Phi2⁻¹ ∈ Pi ∧ Phi2⁻¹ * π * Phi2 ∈ Pi := by
    refine normalises_closure Phi2 Pi ((GammaP : Set (Equiv.Perm H)) ∪ {theta1, theta2}) rfl ?_ ?_
    · rintro g (hg | hg)
      · exact GammaP_le_Pi (hG g hg).1
      · rcases hg with rfl | rfl
        · exact conj_gen_mem Phi2_theta1 (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := (-3)) (v := (-1)) (m := 1) (n := 1) (p := (-1)) (r := (-1)) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
        · exact conj_gen_mem Phi2_theta2 (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := 0) (n := 0) (p := 0) (r := 0) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
    · rintro g (hg | hg)
      · exact GammaP_le_Pi (hG g hg).2
      · rcases hg with rfl | rfl
        · exact conj_gen_mem' Phi2_theta1' (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 1) (v := (-1)) (m := (-1)) (n := (-1)) (p := (-1)) (r := 1) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
        · exact conj_gen_mem' Phi2_theta2' (mul_mem (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := 0) (n := 0) (p := 0) (r := 0) (by omega) (by omega) (by omega)))) (Q_mem_Pi rfl))
  refine ⟨hG, hP, ?_⟩
  refine normalises_closure Phi2 Pihat ((Pi : Set (Equiv.Perm H)) ∪ {sigma}) rfl ?_ ?_
  · rintro g (hg | hg)
    · exact Pi_le_Pihat (hP g hg).1
    · rcases hg with rfl
      exact conj_gen_mem Phi2_sigma (mul_mem (Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := (-1)) (n := 1) (p := 0) (r := 0) (by omega) (by omega) (by omega))))) (Q_mem_Pihat i6))
  · rintro g (hg | hg)
    · exact Pi_le_Pihat (hP g hg).2
    · rcases hg with rfl
      exact conj_gen_mem' Phi2_sigma' (mul_mem (Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP (gam_mem (u := 0) (v := 0) (m := (-1)) (n := (-1)) (p := 0) (r := 0) (by omega) (by omega) (by omega))))) (Q_mem_Pihat i6))


/-- Generic form of the last statement of the affine transport lemma: if `Φ` normalises `Γ` and
conjugates `σ` to `L_c ∘ Q_k` (and back), then conjugation by `Φ` maps the elements `L_γ ∘ σ`
(`γ ∈ Γ`) of `Π̂` with linear part `g_σ` onto the elements `L_{γ'} ∘ Q_k` with linear part of `Q_k`. -/
theorem Phi_sigma_linear {P : Equiv.Perm H} {k : Ix} {c c' : H} (hc : c ∈ Gamma) (hc' : c' ∈ Gamma)
    (hσ : P * sigma = (L c * Q k) * P) (hσ' : sigma * P = P * (L c' * Q k))
    (hG : ∀ π ∈ GammaP, P * π * P⁻¹ ∈ GammaP ∧ P⁻¹ * π * P ∈ GammaP) :
    (∀ γ ∈ Gamma, ∃ γ' ∈ Gamma, P * (L γ * Q i4) * P⁻¹ = L γ' * Q k) ∧
    (∀ γ' ∈ Gamma, ∃ γ ∈ Gamma, P⁻¹ * (L γ' * Q k) * P = L γ * Q i4) := by
  have e1 : P * sigma * P⁻¹ = L c * Q k := by rw [hσ]; group
  constructor
  · intro γ hγ
    obtain ⟨γ1, hγ1, e⟩ := (mem_GammaP_iff _).mp (hG (L γ) (L_mem_GammaP hγ)).1
    refine ⟨γ1 * c, mul_mem hγ1 hc, ?_⟩
    have : P * (L γ * Q i4) * P⁻¹ = (P * L γ * P⁻¹) * (P * sigma * P⁻¹) := by
      rw [Q_i4]; group
    rw [this, e, e1, L_mul, mul_assoc]
  · intro γ' hγ'
    obtain ⟨γ1, hγ1, e⟩ := (mem_GammaP_iff _).mp
      (hG (L (γ' * c⁻¹)) (L_mem_GammaP (mul_mem hγ' (inv_mem hc)))).2
    refine ⟨γ1, hγ1, ?_⟩
    have : P⁻¹ * (L γ' * Q k) * P = (P⁻¹ * L (γ' * c⁻¹) * P) * sigma := by
      have h3 : L γ' * Q k = L (γ' * c⁻¹) * (P * sigma * P⁻¹) := by
        rw [e1, L_mul, L_inv]; group
      rw [h3]; group
    rw [this, e, Q_i4]

/-- Affine transport lemma: conjugation by `Φ_F` maps the elements of `Π̂` with linear part
`g_σ` onto those with linear part `g_σ g_k`, where `F = σθ_k` (`F = σθ₃`, `k = 3`: index `i7`). -/
theorem Phi3_sigma_linear :
    (∀ γ ∈ Gamma, ∃ γ' ∈ Gamma, Phi3 * (L γ * Q i4) * Phi3⁻¹ = L γ' * Q i7) ∧
    (∀ γ' ∈ Gamma, ∃ γ ∈ Gamma, Phi3⁻¹ * (L γ' * Q i7) * Phi3 = L γ * Q i4) :=
  Phi_sigma_linear (by exact gam_mem (by omega) (by omega) (by omega))
    (by exact gam_mem (by omega) (by omega) (by omega)) Phi3_sigma Phi3_sigma'
    Phi3_normalises.1

/-- Same for `F = σθ₁` (`k = 1`: index `i5`). -/
theorem Phi1_sigma_linear :
    (∀ γ ∈ Gamma, ∃ γ' ∈ Gamma, Phi1 * (L γ * Q i4) * Phi1⁻¹ = L γ' * Q i5) ∧
    (∀ γ' ∈ Gamma, ∃ γ ∈ Gamma, Phi1⁻¹ * (L γ' * Q i5) * Phi1 = L γ * Q i4) :=
  Phi_sigma_linear (by exact gam_mem (by omega) (by omega) (by omega))
    (by exact gam_mem (by omega) (by omega) (by omega)) Phi1_sigma Phi1_sigma'
    Phi1_normalises.1

/-- Same for `F = σθ₂` (`k = 2`: index `i6`). -/
theorem Phi2_sigma_linear :
    (∀ γ ∈ Gamma, ∃ γ' ∈ Gamma, Phi2 * (L γ * Q i4) * Phi2⁻¹ = L γ' * Q i6) ∧
    (∀ γ' ∈ Gamma, ∃ γ ∈ Gamma, Phi2⁻¹ * (L γ' * Q i6) * Phi2 = L γ * Q i4) :=
  Phi_sigma_linear (by exact gam_mem (by omega) (by omega) (by omega))
    (by exact gam_mem (by omega) (by omega) (by omega)) Phi2_sigma Phi2_sigma'
    Phi2_normalises.1

end EinsteinSmallDiameter.Nil
