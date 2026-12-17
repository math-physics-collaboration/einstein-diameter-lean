import EinsteinSmallDiameter.Nil.Groups

/-!
# The free-action lemma: `Π` acts freely on `H`

The fixed-point equations of the proof and the parity argument.  The manifold statements of
the lemma ("`X₆ = Π\H` is a compact smooth manifold, the forms descend, `σ` induces an isometric
involution") are not formalised; the algebraic part "`σ` normalises `Π`" is.
-/

namespace EinsteinSmallDiameter.Nil

open H Ix

/-- Free-action lemma, case `k = 0`: a left translation `L_γ` with a fixed point is trivial. -/
theorem lem_free_k0 {γ : H} {y : H} (h : (L γ * Q i0) y = y) : γ = 1 := by
  simp [Q_i0] at h
  simpa using h

/-- Free-action lemma, case `k = 1` (the third and fifth components of the equation
`δ·g₁(y) = y` read `δ³ = δ⁵ = 0`, that is `(γ³,γ⁵) = (-2,0)`, which contradicts
`γ³-γ⁵ ∈ 4ℤ`): no element `L_γ ∘ L_{s₁} ∘ g₁` with `γ ∈ Γ` has a fixed point. -/
theorem lem_free_k1 {γ : H} (hγ : γ ∈ Gamma) (y : H) : (L γ * Q i1) y ≠ y := by
  intro h
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hγ
  have e3 := congrArg H.y3 h
  have e5 := congrArg H.y5 h
  simp [Q, sv, gA, sv1, gam] at e3 e5
  have hp : p = -1 := by
    have : (p : ℝ) = -1 := by linarith
    exact_mod_cast this
  have hr : r = 0 := e5
  omega

/-- Free-action lemma, case `k = 2` (in the same way `k = 2` requires `(γ²,γ⁴) = (-2,0)`). -/
theorem lem_free_k2 {γ : H} (hγ : γ ∈ Gamma) (y : H) : (L γ * Q i2) y ≠ y := by
  intro h
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hγ
  have e2 := congrArg H.y2 h
  have e4 := congrArg H.y4 h
  simp [Q, sv, gA, sv2, gam] at e2 e4
  have hm : m = -1 := by
    have : (m : ℝ) = -1 := by linarith
    exact_mod_cast this
  have hn : n = 0 := e4
  omega

/-- Free-action lemma, case `k = 3`: the first and sixth components of the fixed-point equation give
(with `y² = m-1, y³ = p+1, y⁴ = n, y⁵ = r` from the components `2,…,5`) the equations
`u = (m-1)(p+1) + nr - 2m`, `v = (m-1)r + (p+1)n`, and then `u - v` is odd,
contradicting `u ≡ v (mod 2)`. -/
theorem lem_free_k3 {γ : H} (hγ : γ ∈ Gamma) (y : H) : (L γ * Q i3) y ≠ y := by
  intro h
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hγ
  have e1 := congrArg H.y1 h
  have e2 := congrArg H.y2 h
  have e3 := congrArg H.y3 h
  have e4 := congrArg H.y4 h
  have e5 := congrArg H.y5 h
  have e6 := congrArg H.y6 h
  simp [Q, sv, gA, sv3, gam] at e1 e2 e3 e4 e5 e6
  have y2 : y.y2 = m - 1 := by linarith
  have y3 : y.y3 = p + 1 := by linarith
  have y4 : y.y4 = n := by linarith
  have y5 : y.y5 = r := by linarith
  simp only [y3, y4, y5] at e1 e6
  have hu : u = (m - 1) * (p + 1) + n * r - 2 * m := by
    have : (u : ℝ) = (m - 1) * (p + 1) + n * r - 2 * m := by linear_combination (1 / 2) * e1
    exact_mod_cast this
  have hv : v = (m - 1) * r + (p + 1) * n := by
    have : (v : ℝ) = (m - 1) * r + (p + 1) * n := by linear_combination (1 / 2) * e6
    exact_mod_cast this
  obtain ⟨a, ha⟩ : ∃ a, n = m + 2 * a := ⟨(n - m) / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, r = p + 2 * b := ⟨(r - p) / 2, by omega⟩
  subst ha hb
  have key : u - v = 2 * (-m + 2 * (a * b) + b - a) - 1 := by rw [hu, hv]; ring
  omega

/-- Free-action lemma: `Π` acts freely on `H`: every element of `Π` other than the identity
has no fixed point (equivalently: a fixed point forces the element to be trivial). -/
theorem lem_free {π : Equiv.Perm H} (hπ : π ∈ Pi) (y : H) (hy : π y = y) : π = 1 := by
  obtain ⟨γ, hγ, k, hk, rfl⟩ := Pi_subset_AsetPi hπ
  cases k
  · have := lem_free_k0 hy
    subst this
    rw [L_one, Q_i0]; simp
  · exact absurd hy (lem_free_k1 hγ y)
  · exact absurd hy (lem_free_k2 hγ y)
  · exact absurd hy (lem_free_k3 hγ y)
  all_goals simp [Ix.low] at hk

/-- Same, in the form "nontrivial elements have no fixed point". -/
theorem lem_free' {π : Equiv.Perm H} (hπ : π ∈ Pi) (h1 : π ≠ 1) (y : H) : π y ≠ y :=
  fun hy => h1 (lem_free hπ y hy)

/-- Algebraic part of the last statement of the free-action lemma: `σ` is an involution that normalises `Π`
(so that it induces an involution of `X₆ = Π\H`). -/
theorem lem_free_sigma : sigma * sigma = 1 ∧ ∀ π ∈ Pi, sigma * π * sigma⁻¹ ∈ Pi := by
  refine ⟨by rw [mul_eq_one_iff_eq_inv, sigma_inv], ?_⟩
  intro π hπ
  refine Subgroup.closure_induction (p := fun x _ => sigma * x * sigma⁻¹ ∈ Pi) ?_ ?_ ?_ ?_ hπ
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨γ, hγ, rfl⟩ := (mem_GammaP_iff x).mp hx
      have : sigma * L γ * sigma⁻¹ = L (gσ γ) := by rw [sigma_L]; group
      rw [this]; exact GammaP_le_Pi (L_mem_GammaP (gσ_mem hγ))
    · rcases hx with rfl | rfl
      · rw [sigma_comm_theta1]; simpa using theta1_mem_Pi
      · rw [sigma_comm_theta2]; simpa using theta2_mem_Pi
  · simp
  · intro x y _ _ hx hy
    have : sigma * (x * y) * sigma⁻¹ = (sigma * x * sigma⁻¹) * (sigma * y * sigma⁻¹) := by group
    rw [this]; exact mul_mem hx hy
  · intro x _ hx
    have : sigma * x⁻¹ * sigma⁻¹ = (sigma * x * sigma⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hx

end EinsteinSmallDiameter.Nil
