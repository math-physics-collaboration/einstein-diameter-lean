import EinsteinSmallDiameter.Nil.Lattice

/-!
# The lemma on the groups `Π ⊂ Π̂` (algebraic content)

(a) `Γ` is a subgroup (discreteness/cocompactness: see `Discrete.lean`), (b) the sign automorphisms
preserve `Γ`, (c) `Γ` is normal in `Π̂`, the relations among `θ₁, θ₂, σ`, the quotients and the
eight-pair decomposition.
-/

namespace EinsteinSmallDiameter.Nil

open H Ix

/-- Lemma on the groups, (a) (algebraic part): `Γ` is a subgroup of `H`. This is the
`Subgroup` `Gamma`; and its elements are exactly those of the definition of `Γ` (`mem_Gamma_iff`). -/
theorem lem_groups_a_subgroup : ∃ G : Subgroup H, G = Gamma := ⟨Gamma, rfl⟩

/-- Lemma on the groups, (b): the maps `g_σ, g₁, g₂` are automorphisms of `H` that preserve `Γ`.
(They are automorphisms by construction, as terms of type `H ≃* H`; see `signMap_mul_iff`.)
Here: `g_σ` preserves `Γ` (in both directions). -/
theorem lem_groups_b_sigma (γ : H) : gσ γ ∈ Gamma ↔ γ ∈ Gamma := by
  refine ⟨fun h => ?_, gσ_mem⟩
  have := gσ_mem h
  have e : gσ (gσ γ) = γ := by ext <;> simp
  rwa [e] at this

/-- Lemma on the groups, (b): `g₁` preserves `Γ`. -/
theorem lem_groups_b_g1 (γ : H) : g1 γ ∈ Gamma ↔ γ ∈ Gamma := by
  refine ⟨fun h => ?_, g1_mem⟩
  have := g1_mem h
  have e : g1 (g1 γ) = γ := by ext <;> simp
  rwa [e] at this

/-- Lemma on the groups, (b): `g₂` preserves `Γ`. -/
theorem lem_groups_b_g2 (γ : H) : g2 γ ∈ Gamma ↔ γ ∈ Gamma := by
  refine ⟨fun h => ?_, g2_mem⟩
  have := g2_mem h
  have e : g2 (g2 γ) = γ := by ext <;> simp
  rwa [e] at this

/-! ### (c) -/

/-- `π` conjugates every left translation by an element of `Γ` into one. -/
def CC (π : Equiv.Perm H) : Prop := ∀ γ ∈ Gamma, π * L γ * π⁻¹ ∈ GammaP

lemma CC_mul {a b : Equiv.Perm H} (ha : CC a) (hb : CC b) : CC (a * b) := by
  intro γ hγ
  obtain ⟨γ', hγ', e⟩ := (mem_GammaP_iff _).mp (hb γ hγ)
  have : a * b * L γ * (a * b)⁻¹ = a * (b * L γ * b⁻¹) * a⁻¹ := by group
  rw [this, e]; exact ha γ' hγ'

lemma CC_L {γ0 : H} (h : γ0 ∈ Gamma) : CC (L γ0) := by
  intro γ hγ
  have : L γ0 * L γ * (L γ0)⁻¹ = L (γ0 * γ * γ0⁻¹) := by
    rw [L_mul, L_mul, L_inv]
  rw [this]; exact L_mem_GammaP (mul_mem (mul_mem h hγ) (inv_mem h))

lemma CC_theta1 : CC theta1 := by
  intro γ hγ
  have : theta1 * L γ * theta1⁻¹ = L (sv1 * g1 γ * sv1⁻¹) := by
    rw [theta1_L]; group
  rw [this]; exact L_mem_GammaP (conj1_mem hγ)

lemma CC_theta2 : CC theta2 := by
  intro γ hγ
  have : theta2 * L γ * theta2⁻¹ = L (sv2 * g2 γ * sv2⁻¹) := by
    rw [theta2_L]; group
  rw [this]; exact L_mem_GammaP (conj2_mem hγ)

lemma CC_sigma : CC sigma := by
  intro γ hγ
  have : sigma * L γ * sigma⁻¹ = L (gσ γ) := by
    rw [sigma_L]; group
  rw [this]; exact L_mem_GammaP (gσ_mem hγ)

lemma CC_Q (k : Ix) : CC (Q k) := by
  cases k
  · rw [Q_i0]; intro γ hγ; simpa using L_mem_GammaP hγ
  · rw [Q_i1]; exact CC_theta1
  · rw [Q_i2]; exact CC_theta2
  · rw [Q_i3]; exact CC_mul CC_theta1 CC_theta2
  · rw [Q_i4]; exact CC_sigma
  · rw [Q_i5]; exact CC_mul CC_sigma CC_theta1
  · rw [Q_i6]; exact CC_mul CC_sigma CC_theta2
  · rw [Q_i7]; exact CC_mul CC_sigma (CC_mul CC_theta1 CC_theta2)

lemma CC_of_mem_Pihat {π : Equiv.Perm H} (h : π ∈ Pihat) : CC π := by
  obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset h
  exact CC_mul (CC_L hγ) (CC_Q k)

lemma GammaP_le_Pihat : GammaP ≤ Pihat := fun _ h => Pi_le_Pihat (GammaP_le_Pi h)

/-- Lemma on the groups, (c): `Γ` is normal in `Π̂` (`Γ` acting by left translations;
as a subgroup of `Π̂`). -/
theorem lem_groups_c_normal : (GammaP.subgroupOf Pihat).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨γ, hγ, e⟩ := (mem_GammaP_iff _).mp hn
    have := CC_of_mem_Pihat g.2 γ hγ
    rw [← e] at this
    simpa using this

/-- Lemma on the groups, (c): the elements `θ₁²`, `θ₂²` are left translations by elements of `Γ`:
`θ₁² = L_{(0,0,4,0,0,0)}`. -/
theorem lem_groups_c_theta1_sq :
    theta1 * theta1 = L ⟨0, 0, 4, 0, 0, 0⟩ ∧ (⟨0, 0, 4, 0, 0, 0⟩ : H) ∈ Gamma := by
  have e : (⟨0, 0, 4, 0, 0, 0⟩ : H) = gam 0 0 0 0 2 0 := by ext <;> simp [gam] <;> norm_num
  rw [e]; exact ⟨theta1_sq, gam_mem (by omega) (by omega) (by omega)⟩

/-- `θ₂² = L_{(0,4,0,0,0,0)}`, with `(0,4,0,0,0,0) ∈ Γ`. -/
theorem lem_groups_c_theta2_sq :
    theta2 * theta2 = L ⟨0, 4, 0, 0, 0, 0⟩ ∧ (⟨0, 4, 0, 0, 0, 0⟩ : H) ∈ Gamma := by
  have e : (⟨0, 4, 0, 0, 0, 0⟩ : H) = gam 0 0 2 0 0 0 := by ext <;> simp [gam] <;> norm_num
  rw [e]; exact ⟨theta2_sq, gam_mem (by omega) (by omega) (by omega)⟩

/-- Proof of the lemma on the groups, (c): `θ₁θ₂ = L_{s₃}∘g₃` and `θ₂θ₁ = L_{(-4,2,-2,0,0,0)}∘g₃`. -/
theorem theta1_theta2_formulas :
    theta1 * theta2 = L sv3 * ofAut g3 ∧
    theta2 * theta1 = L ⟨-4, 2, -2, 0, 0, 0⟩ * ofAut g3 := by
  constructor <;> (apply Equiv.ext; intro y; ext <;>
    simp [theta1, theta2, sv1, sv2, sv3] <;> ring)

/-- Lemma on the groups, (c): `θ₁θ₂θ₁⁻¹θ₂⁻¹` is a left translation by an element of `Γ`;
the proof computes it as `L_{(-4,-4,4,0,0,0)}`. -/
theorem lem_groups_c_comm12 :
    theta1 * theta2 * theta1⁻¹ * theta2⁻¹ = L ⟨-4, -4, 4, 0, 0, 0⟩ ∧
      (⟨-4, -4, 4, 0, 0, 0⟩ : H) ∈ Gamma := by
  constructor
  · have h : theta1 * theta2 = L ⟨-4, -4, 4, 0, 0, 0⟩ * (theta2 * theta1) := by
      apply Equiv.ext; intro y; ext <;> simp [theta1, theta2, sv1, sv2] <;> ring
    calc theta1 * theta2 * theta1⁻¹ * theta2⁻¹
        = (theta1 * theta2) * (theta2 * theta1)⁻¹ := by group
      _ = _ := by rw [h]; group
  · have e : (⟨-4, -4, 4, 0, 0, 0⟩ : H) = gam (-2) 0 (-2) 0 2 0 := by
      ext <;> simp [gam] <;> norm_num
    rw [e]; exact gam_mem (by omega) (by omega) (by omega)

/-- Since `g_σ(s₁) = s₁` and `g_σ(s₂) = s₂`, `σ` commutes with `θ₁` and `θ₂`. -/
theorem sigma_comm_theta1 : sigma * theta1 = theta1 * sigma := by
  apply Equiv.ext; intro y; ext <;> simp [sigma, theta1, sv1] <;> ring

theorem sigma_comm_theta2 : sigma * theta2 = theta2 * sigma := by
  apply Equiv.ext; intro y; ext <;> simp [sigma, theta2, sv2] <;> ring

/-- Lemma on the groups, (c): the commutators of `σ` with `θ₁`, `θ₂` are left translations by
elements of `Γ` (here: by `0`). -/
theorem lem_groups_c_sigma_comm :
    sigma * theta1 * sigma⁻¹ * theta1⁻¹ = L 1 ∧ sigma * theta2 * sigma⁻¹ * theta2⁻¹ = L 1 := by
  rw [L_one]
  constructor
  · rw [sigma_comm_theta1]; group
  · rw [sigma_comm_theta2]; group

/-- Lemma on the groups, (c): `Π/Γ ≅ (ℤ₂)²`, `Π̂/Γ ≅ (ℤ₂)³`.  Formalised via the "linear part"
homomorphism `linHom : Π̂ → ℝ × ℝ × ℝ` (`π ↦ (g₂,g₃,g₄)`): its kernel is exactly `Γ` (acting by
left translations) and its image is the set `{±1}³` of eight elements (an elementary abelian
`2`-group).  By the first isomorphism theorem `Π̂/Γ ≅ {±1}³`.  -/
theorem lem_groups_c_quotient_hat :
    linHom.ker = GammaP.subgroupOf Pihat ∧
      Set.range linHom =
        {x : ℝ × ℝ × ℝ | (x.1 = 1 ∨ x.1 = -1) ∧ (x.2.1 = 1 ∨ x.2.1 = -1) ∧
          (x.2.2 = 1 ∨ x.2.2 = -1)} :=
  ⟨linHom_ker, linHom_range⟩

/-- The restriction of `linHom` to `Π`. -/
def linHomPi : Pi →* ℝ × ℝ × ℝ := linHom.comp (Subgroup.inclusion Pi_le_Pihat)

/-- Lemma on the groups, (c): `Π/Γ ≅ (ℤ₂)²`: the restriction of `linHom` to `Π` has kernel `Γ` and
image `{(a,b,a) : a,b ∈ {±1}}` (four elements). -/
theorem lem_groups_c_quotient_Pi :
    linHomPi.ker = GammaP.subgroupOf Pi ∧
      Set.range linHomPi =
        {x : ℝ × ℝ × ℝ | (x.1 = 1 ∨ x.1 = -1) ∧ (x.2.1 = 1 ∨ x.2.1 = -1) ∧ x.2.2 = x.1} := by
  constructor
  · ext ⟨π, hπ⟩
    have h2 : linHom ⟨π, Pi_le_Pihat hπ⟩ = 1 ↔ π ∈ GammaP := by
      have := congrArg (fun K => (⟨π, Pi_le_Pihat hπ⟩ : Pihat) ∈ K) linHom_ker
      simpa [MonoidHom.mem_ker, Subgroup.mem_subgroupOf] using this
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact h2
  · ext x
    constructor
    · rintro ⟨⟨π, hπ⟩, rfl⟩
      obtain ⟨γ, hγ, k, hk, rfl⟩ := Pi_subset_AsetPi hπ
      simp only [linHomPi, MonoidHom.comp_apply, linHom_apply, Subgroup.coe_inclusion]
      rw [linSign_LQ]
      cases k <;> first | (exfalso; revert hk; decide) | simp [sg]
    · intro hx
      simp only [Set.mem_ofPred_eq] at hx
      obtain ⟨a, b, c⟩ := x
      simp only at hx
      have : ∃ k : Ix, k.low = true ∧ sg k = (a, b, c) := by
        rcases hx with ⟨h1 | h1, h2 | h2, h3⟩ <;> subst h1 h2 <;> subst h3
        · exact ⟨i0, rfl, rfl⟩
        · exact ⟨i2, rfl, rfl⟩
        · exact ⟨i1, rfl, rfl⟩
        · exact ⟨i3, rfl, rfl⟩
      obtain ⟨k, hk, hsk⟩ := this
      refine ⟨⟨Q k, Q_mem_Pi hk⟩, ?_⟩
      simp only [linHomPi, MonoidHom.comp_apply, linHom_apply, Subgroup.coe_inclusion]
      have := linSign_LQ 1 k
      rw [L_one, one_mul] at this
      rw [this, hsk]

/-- Lemma on the groups, (c): every element of `Π̂` is of the form `L_γ ∘ L_s ∘ g` with `γ ∈ Γ`
and `(s,g)` one of the eight pairs `(0,1),(s₁,g₁),(s₂,g₂),(s₃,g₃),(0,g_σ),(s₁,g_σg₁),
(s₂,g_σg₂),(s₃,g_σg₃)`; the first four pairs give the elements of `Π`.  Here with the
pairs given by `sv k`, `gA k` (`k : Ix`), and `Ix.low k` marking the first four. -/
theorem lem_groups_c_decomposition :
    (∀ π ∈ Pihat, ∃ γ ∈ Gamma, ∃ k : Ix, π = L γ * L (sv k) * ofAut (gA k)) ∧
    (∀ π ∈ Pi, ∃ γ ∈ Gamma, ∃ k : Ix, k.low = true ∧ π = L γ * L (sv k) * ofAut (gA k)) ∧
    (∀ γ ∈ Gamma, ∀ k : Ix, L γ * L (sv k) * ofAut (gA k) ∈ Pihat) ∧
    (∀ γ ∈ Gamma, ∀ k : Ix, k.low = true → L γ * L (sv k) * ofAut (gA k) ∈ Pi) ∧
    (∀ γ ∈ Gamma, ∀ k : Ix, k.low = false → L γ * L (sv k) * ofAut (gA k) ∈ Pihat ∧
      L γ * L (sv k) * ofAut (gA k) ∉ Pi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ
    obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hπ
    exact ⟨γ, hγ, k, by simp [Q, mul_assoc]⟩
  · intro π hπ
    obtain ⟨γ, hγ, k, hk, rfl⟩ := Pi_subset_AsetPi hπ
    exact ⟨γ, hγ, k, hk, by simp [Q, mul_assoc]⟩
  · intro γ hγ k
    have := Aset_subset_Pihat (⟨γ, hγ, k, rfl⟩ : L γ * Q k ∈ Aset)
    simpa [Q, mul_assoc] using this
  · intro γ hγ k hk
    have := AsetPi_subset_Pi (⟨γ, hγ, k, hk, rfl⟩ : L γ * Q k ∈ AsetPi)
    simpa [Q, mul_assoc] using this
  · intro γ hγ k hk
    refine ⟨by simpa [Q, mul_assoc] using Aset_subset_Pihat (⟨γ, hγ, k, rfl⟩ : L γ * Q k ∈ Aset), ?_⟩
    intro hmem
    obtain ⟨γ', hγ', k', hk', e⟩ := Pi_subset_AsetPi hmem
    have e' : L γ * Q k = L γ' * Q k' := by simpa [Q, mul_assoc] using e
    have := LQ_eq_index e'
    subst this
    rw [hk] at hk'
    exact Bool.false_ne_true hk'

end EinsteinSmallDiameter.Nil
