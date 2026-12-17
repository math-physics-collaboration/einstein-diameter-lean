import EinsteinSmallDiameter.Nil.PlanesProps

/-!
# The complement of the planes, the free action of `Π̂` on it, and the product chart

Everything here is set-theoretic or polynomial: `H` carries no topology in `Nil/Group.lean`, so
openness of `H°` and smoothness of the chart are not stated in this file (they need the smooth structure of
`H ≅ ℝ⁶`).
-/

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil
open scoped Pointwise

/-- The union of all planes (the fixed point sets in `H` of the elements of `Π̂ ∖ Π`):
the planes `plane F a b c` of the table with labels of the stated parities. -/
def planeSet : Set H :=
  {y | ∃ (F : Fam) (a b c : ℤ), F.par a b c ∧ y ∈ plane F a b c}

/-- `H° = H ∖ ⋃ planes`, the complement of the planes. The bulk of the seven-manifold is a circle
bundle over a quotient of (an open subset of) this set. -/
def Hcirc : Set H := planeSetᶜ

/-- For `π ∈ Π̂`: `π ∈ Π` iff the first and third signs of `linSign π` agree. -/
lemma mem_Pi_iff_linSign {π : Equiv.Perm H} (hπ : π ∈ Pihat) :
    π ∈ Pi ↔ (linSign π).1 = (linSign π).2.2 := by
  obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hπ
  rw [linSign_LQ]
  have : (L γ * Q k ∈ Pi) ↔ k.low = true := by
    constructor
    · intro h
      obtain ⟨γ', hγ', k', hk', e⟩ := Pi_subset_AsetPi h
      rw [LQ_eq_index e]; exact hk'
    · intro h; exact AsetPi_subset_Pi ⟨γ, hγ, k, h, rfl⟩
  rw [this]
  cases k <;> simp [sg, Ix.low] <;> norm_num

/-- The entries of `linSign π` are `±1` for `π ∈ Π̂`. -/
lemma linSign_pm {π : Equiv.Perm H} (hπ : π ∈ Pihat) :
    ((linSign π).1 = 1 ∨ (linSign π).1 = -1) ∧ ((linSign π).2.1 = 1 ∨ (linSign π).2.1 = -1) ∧
    ((linSign π).2.2 = 1 ∨ (linSign π).2.2 = -1) := by
  obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hπ
  rw [linSign_LQ]
  cases k <;> simp [sg]

/-- Auxiliary: a point off all planes is sent off all planes by `Π̂`. -/
theorem mapsTo_aux {π : Equiv.Perm H} (hπ : π ∈ Pihat) (y : H)
    (hy : ¬ ∃ (F : Fam) (a b c : ℤ), F.par a b c ∧ y ∈ plane F a b c) :
    ¬ ∃ (F : Fam) (a b c : ℤ), F.par a b c ∧ π y ∈ plane F a b c := by
  rintro ⟨F, a, b, c, hp, hmem⟩
  obtain ⟨τ, hτ, hτn, he⟩ := lem_planes_table.2 F a b c hp
  apply hy
  have hπi := inv_mem hπ
  have hτ'mem : π⁻¹ * τ * π⁻¹⁻¹ ∈ Pihat := mul_mem (mul_mem hπi hτ) (inv_mem hπi)
  have hlin := linSign_conj hπi hτ
  have hn : π⁻¹ * τ * π⁻¹⁻¹ ∉ Pi := by
    intro h
    apply hτn
    rw [mem_Pi_iff_linSign hτ, ← hlin]
    exact (mem_Pi_iff_linSign hτ'mem).1 h
  have hfix : y ∈ Fix (π⁻¹ * τ * π⁻¹⁻¹) := by
    have : π y ∈ Fix τ := he ▸ hmem
    simp only [Fix, Set.mem_ofPred_eq] at this ⊢
    simp [this]
  obtain ⟨F', a', b', c', hp', he'⟩ := lem_planes_table.1 _ hτ'mem hn ⟨y, hfix⟩
  exact ⟨F', a', b', c', hp', he' ▸ hfix⟩

/-- Every element of `Π̂` maps `H°` into itself (`Π̂` permutes the planes, since
`π (Fix τ) = Fix (π τ π⁻¹)` and `Π` is normal in `Π̂`; a consequence of the lemma on the planes). -/
theorem Pihat_mapsTo_Hcirc {π : Equiv.Perm H} (hπ : π ∈ Pihat) :
    Set.MapsTo π Hcirc Hcirc := by
  intro y hy
  exact mapsTo_aux hπ y hy

/-- `Π̂` acts freely on `H°`: an element of `Π̂` that fixes a point of `H°` is the
identity. Elements of `Π` act freely on `H` (`lem_free`), and a nonempty fixed point set of an
element of `Π̂ ∖ Π` is a plane (`lem_planes_table`), hence disjoint from `H°`.
This is why `Π̂ \ H° = B/σ` is a manifold without an orbifold locus. -/
theorem Pihat_free_on_Hcirc {π : Equiv.Perm H} (hπ : π ∈ Pihat) {y : H} (hy : y ∈ Hcirc)
    (hfix : π y = y) : π = 1 := by
  by_cases hp : π ∈ Pi
  · exact lem_free hp y hfix
  · exfalso
    obtain ⟨F, a, b, c, hpar, he⟩ := lem_planes_table.1 π hπ hp ⟨y, hfix⟩
    exact hy ⟨F, a, b, c, hpar, he ▸ (show y ∈ Fix π from hfix)⟩

/-- The stabiliser in `Π` of the plane with labels `(a,b,c)` of the family `F` (`Π_P`;
`Σ_F = Π_P \ P`). -/
def planeStab (F : Fam) (a b c : ℤ) : Subgroup (Equiv.Perm H) :=
  Pi ⊓ MulAction.stabilizer (Equiv.Perm H) (plane F a b c)

/-- `Π` has index two in `Π̂`: for `a, b ∈ Π̂`, `a * b ∈ Π` iff
(`a ∈ Π ↔ b ∈ Π`). Indeed `Π̂/Γ ≅ ℤ₂³`, `Π/Γ ≅ ℤ₂²`.

Proof plan: write `a = L γ * Q k`, `b = L γ' * Q k'` (`Pihat_subset_Aset`); `a ∈ Π` iff `k.low`
(`AsetPi_subset_Pi`, `LQ_mem_high`); the index of a product is read off from `linSign`
(`linSign_mul`, `linSign_LQ`, `sg_injective`): `k.low` iff the second component of
`linSign` times the third is `1` (`w = g₂ g₄`); finish by `cases k <;> cases k'`. -/
theorem mem_Pi_mul_iff {a b : Equiv.Perm H} (ha : a ∈ Pihat) (hb : b ∈ Pihat) :
    a * b ∈ Pi ↔ (a ∈ Pi ↔ b ∈ Pi) := by
  rw [mem_Pi_iff_linSign (mul_mem ha hb), mem_Pi_iff_linSign ha, mem_Pi_iff_linSign hb,
    linSign_mul (Pihat_subset_Aset ha) (Pihat_subset_Aset hb)]
  obtain ⟨h1, h2, h3⟩ := linSign_pm ha
  obtain ⟨h1', h2', h3'⟩ := linSign_pm hb
  simp only [Prod.fst_mul, Prod.snd_mul]
  rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> rcases h1' with h1' | h1' <;>
    rcases h3' with h3' | h3' <;> simp [h1, h3, h1', h3'] <;> norm_num

/-- The orientation character `w : Π̂ → {±1}` of the bulk circle bundle: `w π = 1` for `π ∈ Π`,
`w π = −1` for `π ∈ Π̂ ∖ Π` (`w` is the character of the double covering
`B → B/σ`). -/
noncomputable def wPihat : Pihat →* ℤˣ where
  toFun π := by classical exact if π.1 ∈ Pi then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have h := mem_Pi_mul_iff a.2 b.2
    simp only [Subgroup.coe_mul]
    by_cases ha : a.1 ∈ Pi <;> by_cases hb : b.1 ∈ Pi <;> simp_all

/-- `Π̂` maps `H°` onto itself: membership is preserved in both directions. -/
theorem Pihat_mem_Hcirc_iff {π : Equiv.Perm H} (hπ : π ∈ Pihat) (y : H) :
    y ∈ Hcirc ↔ π y ∈ Hcirc := by
  refine ⟨fun hy => Pihat_mapsTo_Hcirc hπ hy, fun hy => ?_⟩
  have := Pihat_mapsTo_Hcirc (inv_mem hπ) hy
  simpa using this

/-! ### The product chart near the plane `N_σ = {y⁴ = y⁵ = y⁶ = 0}`

`Ψ(n, x) = n · (0,0,0,x⁴,x⁵,x⁶)` for `n ∈ N_σ`. With `X = (L₂x⁴, L₃x⁵, L_T x⁶)` these
are the transverse coordinates, and the pulled-back coframe is exactly the one of
the product-frame lemma (`e¹ = λ¹ − 2m̃X⁴dX⁵`, `e⁶ = dX⁶ + 2m̃(X⁵λ² + X⁴λ³)`, …). -/

/-- The product chart `Ψ(n, x) = (n¹, n², n³, x⁴, x⁵, x⁶ + n²x⁵ + n³x⁴)` near `N_σ`, in unscaled
transverse coordinates `x` (with the explicit section
`s(x) = (0,0,0,x)`). -/
def prodChart (n1 n2 n3 x4 x5 x6 : ℝ) : H :=
  ⟨n1, n2, n3, x4, x5, x6 + n2 * x5 + n3 * x4⟩

/-- The inverse of the product chart: `y ↦ (y¹, y², y³; y⁴, y⁵, y⁶ − y²y⁵ − y³y⁴)`; the last three
entries are the unscaled transverse coordinates of `N_σ`
(`X_P = (L₂y⁴, L₃y⁵, L_T(y⁶ − y²y⁵ − y³y⁴))`). -/
def prodChartInv (y : H) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((y.y1, y.y2, y.y3), (y.y4, y.y5, y.y6 - y.y2 * y.y5 - y.y3 * y.y4))

/-- The product chart is left multiplication of the point `(0,0,0,x)` by `n ∈ N_σ`. -/
theorem prodChart_eq_mul (n1 n2 n3 x4 x5 x6 : ℝ) :
    prodChart n1 n2 n3 x4 x5 x6 = (⟨n1, n2, n3, 0, 0, 0⟩ : H) * ⟨0, 0, 0, x4, x5, x6⟩ := by
  ext <;> simp [prodChart]

/-- `prodChartInv` is a left inverse of the product chart. -/
theorem prodChartInv_prodChart (n1 n2 n3 x4 x5 x6 : ℝ) :
    prodChartInv (prodChart n1 n2 n3 x4 x5 x6) = ((n1, n2, n3), (x4, x5, x6)) := by
  simp [prodChartInv, prodChart]
  ring

/-- `prodChartInv` is a right inverse of the product chart: the chart is a bijection `ℝ³ × ℝ³ → H`
(polynomial with polynomial inverse). -/
theorem prodChart_prodChartInv (y : H) :
    prodChart (prodChartInv y).1.1 (prodChartInv y).1.2.1 (prodChartInv y).1.2.2
      (prodChartInv y).2.1 (prodChartInv y).2.2.1 (prodChartInv y).2.2.2 = y := by
  ext <;> simp [prodChartInv, prodChart]
  ring

/-- In the product chart the involution `σ = g_σ` is `(n, x) ↦ (n, −x)`. -/
theorem sigma_prodChart (n1 n2 n3 x4 x5 x6 : ℝ) :
    sigma (prodChart n1 n2 n3 x4 x5 x6) = prodChart n1 n2 n3 (-x4) (-x5) (-x6) := by
  rw [sigma_apply]
  ext <;> simp [prodChart]
  ring

/-- The plane `N_σ` (labels `(0,0,0)` of the family `σ`) is the image of `x = 0` under the product
chart (`P = N_σ` is `{X_P = 0}`). -/
theorem prodChart_zero_mem_plane (n1 n2 n3 : ℝ) :
    prodChart n1 n2 n3 0 0 0 ∈ plane Fam.F0 0 0 0 := by
  simp [prodChart, plane]

end EinsteinSmallDiameter.Construction
