import EinsteinSmallDiameter.Approx.Forms
import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux0
import EinsteinSmallDiameter.Nil.Fixed
import EinsteinSmallDiameter.Construction.Complement

/-!
# Sign tables of `Π̂` on the coframe (helper of `exists_kernelForms`)

For `π ∈ Π̂` (affine in the chart `toE6`) one has `π^*ηⁱ = sᵢ ηⁱ` with signs `sᵢ = ±1` satisfying, with
`w = wPihat π` the sign of `θ`, the relations that make the seven kernel forms
`θ∧e¹⁶, θ∧e²⁴, θ∧e³⁵, e¹²³, e¹⁴⁵, e³⁴⁶, e²⁵⁶` invariant (`SignRel`). Proof: the generators
(`L_γ`, `θ₁`, `θ₂`, `σ`) have explicit sign vectors, and both properties are multiplicative.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil

/-- affine map from linear part and translation -/
noncomputable def kAff (A : E6 →L[ℝ] E6) (b : E6) : E6 →ᵃ[ℝ] E6 :=
  (A : E6 →ₗ[ℝ] E6).toAffineMap + AffineMap.const ℝ E6 b

theorem kAff_apply (A : E6 →L[ℝ] E6) (b w : E6) : kAff A b w = A w + b := by
  simp [kAff]

theorem kAff_linear (A : E6 →L[ℝ] E6) (b : E6) : (kAff A b).linear = (A : E6 →ₗ[ℝ] E6) := by
  ext w i
  simp [kAff]

/-- `π^* ηⁱ = sᵢ ηⁱ` for a permutation of `H` that is affine in the coordinates. -/
def EtaSigns (π : Equiv.Perm H) (s : Fin 6 → ℝ) : Prop :=
  ∃ f : E6 →ᵃ[ℝ] E6, (∀ y, toE6 (π y) = f (toE6 y)) ∧
    ∀ i y v, etaLin (π y) i (f.linear v) = s i * etaLin y i v

/-- the sign relations making the seven kernel forms invariant, `w` the sign of `θ`. -/
def SignRel (s : Fin 6 → ℝ) (w : ℝ) : Prop :=
  (∀ i, s i = 1 ∨ s i = -1) ∧ (w = 1 ∨ w = -1) ∧
    w * s 0 * s 5 = 1 ∧ w * s 1 * s 3 = 1 ∧ w * s 2 * s 4 = 1 ∧ s 0 * s 1 * s 2 = 1 ∧
    s 0 * s 3 * s 4 = 1 ∧ s 2 * s 3 * s 5 = 1 ∧ s 1 * s 4 * s 5 = 1

theorem EtaSigns.mul {π ρ : Equiv.Perm H} {s t : Fin 6 → ℝ} (h : EtaSigns π s) (h' : EtaSigns ρ t) :
    EtaSigns (π * ρ) (fun i ↦ s i * t i) := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨g, hg, ht⟩ := h'
  refine ⟨f.comp g, fun y ↦ ?_, fun i y v ↦ ?_⟩
  · simp [Equiv.Perm.mul_apply, hf, hg]
  · rw [Equiv.Perm.mul_apply, AffineMap.comp_linear]
    show etaLin (π (ρ y)) i (f.linear (g.linear v)) = _
    rw [hs, ht]; ring

theorem EtaSigns.one : EtaSigns 1 (fun _ ↦ 1) :=
  ⟨AffineMap.id ℝ E6, fun y ↦ by simp, fun i y v ↦ by simp⟩

theorem EtaSigns.inv {π : Equiv.Perm H} {s : Fin 6 → ℝ} (hπ : π ∈ Pihat)
    (hs1 : ∀ i, s i = 1 ∨ s i = -1) (h : EtaSigns π s) : EtaSigns π⁻¹ s := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨f', hf'⟩ := isAffPerm_of_mem_Pihat (inv_mem hπ)
  have hff : ∀ z : E6, f (f' z) = z := by
    intro z
    have h1 := hf (π⁻¹ (toE6.symm z))
    have h2 : toE6 (π⁻¹ (toE6.symm z)) = f' z := by rw [hf']; simp
    rw [h2] at h1
    simpa using h1.symm
  have hlin : ∀ v : E6, f.linear (f'.linear v) = v := by
    intro v
    have e1 : f'.linear v = f' v -ᵥ f' 0 := by
      simpa using f'.linearMap_vsub v 0
    have e2 := f.linearMap_vsub (f' v) (f' 0)
    rw [e1, e2, hff, hff]
    simp
  refine ⟨f', hf', fun i y v ↦ ?_⟩
  have := hs i (π⁻¹ y) (f'.linear v)
  rw [hlin v, show π (π⁻¹ y) = y from π.apply_symm_apply y] at this
  rcases hs1 i with h1 | h1 <;> rw [h1] at this ⊢ <;> linarith

theorem etaSigns_L (a : H) : EtaSigns (L a) (fun _ ↦ 1) := by
  refine ⟨kAff (leftLin a) (toE6 a), fun y ↦ ?_, fun i y v ↦ ?_⟩
  · rw [kAff_apply, L_apply, toE6_mul, add_comm]
  · rw [kAff_linear]
    show etaLin (a * y) i (leftLin a v) = 1 * etaLin y i v
    rw [one_mul]
    fin_cases i <;> simp [etaLin, dy, leftLin_apply, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring

theorem etaSigns_sigma : EtaSigns sigma ![1, 1, 1, -1, -1, -1] := by
  let A := linMap6 ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2,
    -LinearMap.proj 3, -LinearMap.proj 4, -LinearMap.proj 5]
  refine ⟨kAff A 0, fun y ↦ ?_, fun i y v ↦ ?_⟩
  · rw [kAff_apply]
    ext i; fin_cases i <;> simp [sigma_apply, A, linMap6]
  · rw [kAff_linear]
    fin_cases i <;> simp [etaLin, dy, sigma_apply, A, linMap6] <;> ring

theorem etaSigns_theta1 : EtaSigns theta1 ![-1, -1, 1, -1, 1, -1] := by
  let A := linMap6 ![-LinearMap.proj 0, -LinearMap.proj 1, LinearMap.proj 2,
    -LinearMap.proj 3, LinearMap.proj 4, -LinearMap.proj 5 - (2:ℝ) • LinearMap.proj 3]
  refine ⟨kAff A (WithLp.toLp 2 ![0, 0, 2, 0, 0, 0]), fun y ↦ ?_, fun i y v ↦ ?_⟩
  · rw [kAff_apply]
    ext i; fin_cases i <;> simp [theta1_apply, A, linMap6] <;> ring
  · rw [kAff_linear]
    fin_cases i <;> simp [etaLin, dy, theta1_apply, A, linMap6] <;> ring

theorem etaSigns_theta2 : EtaSigns theta2 ![-1, 1, -1, 1, -1, -1] := by
  let A := linMap6 ![-LinearMap.proj 0 - (2:ℝ) • LinearMap.proj 2, LinearMap.proj 1, -LinearMap.proj 2,
    LinearMap.proj 3, -LinearMap.proj 4, -LinearMap.proj 5 - (2:ℝ) • LinearMap.proj 4]
  refine ⟨kAff A (WithLp.toLp 2 ![0, 2, 0, 0, 0, 0]), fun y ↦ ?_, fun i y v ↦ ?_⟩
  · rw [kAff_apply]
    ext i; fin_cases i <;> simp [theta2_apply, A, linMap6] <;> ring
  · rw [kAff_linear]
    fin_cases i <;> simp [etaLin, dy, theta2_apply, A, linMap6] <;> ring

theorem SignRel.mul {s t : Fin 6 → ℝ} {w w' : ℝ} (h : SignRel s w) (h' : SignRel t w') :
    SignRel (fun i ↦ s i * t i) (w * w') := by
  obtain ⟨hs, hw, a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨ht, hw', b1, b2, b3, b4, b5, b6, b7⟩ := h'
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hs i with h | h <;> rcases ht i with h' | h' <;> simp [h, h']
  · rcases hw with h | h <;> rcases hw' with h' | h' <;> simp [h, h']
  · linear_combination (w' * t 0 * t 5) * a1 + b1
  · linear_combination (w' * t 1 * t 3) * a2 + b2
  · linear_combination (w' * t 2 * t 4) * a3 + b3
  · linear_combination (t 0 * t 1 * t 2) * a4 + b4
  · linear_combination (t 0 * t 3 * t 4) * a5 + b5
  · linear_combination (t 2 * t 3 * t 5) * a6 + b6
  · linear_combination (t 1 * t 4 * t 5) * a7 + b7

theorem signRel_one : SignRel (fun _ ↦ 1) 1 := by
  refine ⟨fun _ ↦ Or.inl rfl, Or.inl rfl, ?_⟩; norm_num

theorem signRel_theta1 : SignRel ![-1, -1, 1, -1, 1, -1] 1 := by
  refine ⟨fun i ↦ ?_, Or.inl rfl, ?_⟩
  · fin_cases i <;> simp
  · norm_num

theorem signRel_theta2 : SignRel ![-1, 1, -1, 1, -1, -1] 1 := by
  refine ⟨fun i ↦ ?_, Or.inl rfl, ?_⟩
  · fin_cases i <;> simp
  · norm_num

theorem signRel_sigma : SignRel ![1, 1, 1, -1, -1, -1] (-1) := by
  refine ⟨fun i ↦ ?_, Or.inr rfl, ?_⟩
  · fin_cases i <;> simp
  · norm_num

theorem pi_etaSigns {π : Equiv.Perm H} (hπ : π ∈ Pi) :
    ∃ s, EtaSigns π s ∧ SignRel s 1 := by
  induction hπ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨γ, _, rfl⟩ := (mem_GammaP_iff x).1 hx
      exact ⟨_, etaSigns_L γ, signRel_one⟩
    · rcases hx with rfl | rfl
      · exact ⟨_, etaSigns_theta1, signRel_theta1⟩
      · exact ⟨_, etaSigns_theta2, signRel_theta2⟩
  | one => exact ⟨_, EtaSigns.one, signRel_one⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨s, hs, hr⟩ := ihx
    obtain ⟨t, ht, hr'⟩ := ihy
    have := hr.mul hr'
    rw [mul_one] at this
    exact ⟨_, hs.mul ht, this⟩
  | inv x hx ihx =>
    obtain ⟨s, hs, hr⟩ := ihx
    exact ⟨s, hs.inv (Pi_le_Pihat hx) hr.1, hr⟩

theorem wPihat_of_mem_Pi {π : Equiv.Perm H} (h : π ∈ Pihat) (hp : π ∈ Pi) :
    (((wPihat ⟨π, h⟩ : ℤˣ) : ℤ) : ℝ) = 1 := by
  have : wPihat ⟨π, h⟩ = 1 := by
    classical
    simp [wPihat, hp]
  rw [this]; simp

theorem wPihat_sigma (h : sigma ∈ Pihat) : (((wPihat ⟨sigma, h⟩ : ℤˣ) : ℤ) : ℝ) = -1 := by
  have : wPihat ⟨sigma, h⟩ = -1 := by
    classical
    simp [wPihat, sigma_not_mem_Pi]
  rw [this]; simp

theorem pihat_etaSigns {π : Equiv.Perm H} (hπ : π ∈ Pihat) :
    ∃ s, EtaSigns π s ∧ SignRel s (((wPihat ⟨π, hπ⟩ : ℤˣ) : ℤ) : ℝ) := by
  have key : ∀ x : Equiv.Perm H, x ∈ Pihat → ∀ h : x ∈ Pihat,
      ∃ s, EtaSigns x s ∧ SignRel s (((wPihat ⟨x, h⟩ : ℤˣ) : ℤ) : ℝ) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro h
      rcases hx with hx | hx
      · obtain ⟨s, hs, hr⟩ := pi_etaSigns hx
        exact ⟨s, hs, by rw [wPihat_of_mem_Pi h hx]; exact hr⟩
      · rcases hx with rfl
        exact ⟨_, etaSigns_sigma, by rw [wPihat_sigma h]; exact signRel_sigma⟩
    | one =>
      intro h
      refine ⟨_, EtaSigns.one, ?_⟩
      have : wPihat ⟨1, h⟩ = 1 := map_one wPihat
      rw [this]; simpa using signRel_one
    | mul x y hx hy ihx ihy =>
      intro h
      obtain ⟨s, hs, hr⟩ := ihx hx
      obtain ⟨t, ht, hr'⟩ := ihy hy
      refine ⟨_, hs.mul ht, ?_⟩
      have e : wPihat ⟨x * y, h⟩ = wPihat ⟨x, hx⟩ * wPihat ⟨y, hy⟩ :=
        map_mul wPihat ⟨x, hx⟩ ⟨y, hy⟩
      rw [e]; push_cast
      exact hr.mul hr'
    | inv x hx ihx =>
      intro h
      obtain ⟨s, hs, hr⟩ := ihx hx
      refine ⟨s, hs.inv hx hr.1, ?_⟩
      have e : wPihat ⟨x⁻¹, h⟩ = (wPihat ⟨x, hx⟩)⁻¹ := map_inv wPihat ⟨x, hx⟩
      rw [e, Int.units_inv_eq_self]
      exact hr
  exact key π hπ hπ

end Approx
end EinsteinSmallDiameter
