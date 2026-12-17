import EinsteinSmallDiameter.AHL2.AnalysisLeaves

/-!
# Proofs of lemmas IN3, IN4: vanishing of `P` from the lifts and `Q₈`
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.InvarianceIN3Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {G : AtiyahHitchinGeometry}

theorem alt2_ext (φ ψ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (h : ∀ v w : C2, φ ![v, w] = ψ ![v, w]) : φ = ψ := by
  ext m
  have : m = ![m 0, m 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [this]
  exact h _ _

theorem sqNorm_Ls (j : Fin 3) (s : ℝ) (z : C2) : sqNorm (Ls j s z) = sqNorm z := by
  obtain ⟨L, hL, hn, -⟩ := ModelLeaves.Ls_spec j s
  rw [← hL z]
  exact hn z

theorem sqNorm_I (z : C2) : sqNorm (Complex.I • z) = sqNorm z := by
  simp [sqNorm, Complex.normSq_mul]

theorem sqNorm_J (z : C2) : sqNorm (Jq z) = sqNorm z := by
  simp [sqNorm, Jq, EndModel.J, add_comm]

theorem sqNorm_slice {t : ℝ} (ht : 0 ≤ t) : sqNorm (zSlice t) = t := by
  simp [sqNorm, zSlice, Complex.normSq_ofReal, Real.mul_self_sqrt ht]

theorem pform_slice (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hLs : ∀ (j : Fin 3) (s : ℝ) {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      Pform G β (Ls j s z) ![Ls j s v, Ls j s w] = Pform G β z ![v, w])
    (hQ8 : ∀ {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      Pform G β (Complex.I • z) ![Complex.I • v, Complex.I • w] = Pform G β z ![v, w] ∧
        Pform G β (Jq z) ![Jq v, Jq w] = Pform G β z ![v, w])
    {t : ℝ} (ht : Real.pi < t) : Pform G β (zSlice t) = 0 := by
  have ht0 : 0 ≤ t := (Real.pi_pos.trans ht).le
  have hz0 : Real.pi < sqNorm (zSlice t) := by rw [sqNorm_slice ht0]; exact ht
  have h1 : ∀ v w : C2, Pform G β (zSlice t) ![T1 v, T1 w] = Pform G β (zSlice t) ![v, w] := by
    intro v w
    have a := hLs 2 Real.pi hz0 v w
    rw [(AHL2.GroupLeaves.slice_relations t v).1, ← (AHL2.GroupLeaves.slice_relations t v).2.2.1,
      ← (AHL2.GroupLeaves.slice_relations t w).2.2.1] at a
    rw [← a]
    exact ((hQ8 hz0 (T1 v) (T1 w)).1).symm
  have h2 : ∀ v w : C2, Pform G β (zSlice t) ![T2 v, T2 w] = Pform G β (zSlice t) ![v, w] := by
    intro v w
    have a := hLs 1 Real.pi hz0 v w
    rw [(AHL2.GroupLeaves.slice_relations t v).2.1, ← (AHL2.GroupLeaves.slice_relations t v).2.2.2,
      ← (AHL2.GroupLeaves.slice_relations t w).2.2.2] at a
    rw [← a]
    have hJ := hQ8 hz0
    have hz1 : Real.pi < sqNorm (Jq (zSlice t)) := by rw [sqNorm_J]; exact hz0
    have hz2 : Real.pi < sqNorm (Complex.I • Jq (zSlice t)) := by rw [sqNorm_I]; exact hz1
    have e1 := (hQ8 hz2 (Complex.I • Jq (T2 v)) (Complex.I • Jq (T2 w))).1
    have e2 := (hQ8 hz1 (Jq (T2 v)) (Jq (T2 w))).1
    have e3 := (hQ8 hz0 (T2 v) (T2 w)).2
    simp only [pow_two, ← smul_smul] at *
    rw [e1, e2, e3]
  exact AHL2.AlgebraLeaves.alt_eq_zero_of_T1_T2 _ h1 h2

theorem pform_zero (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hLs : ∀ (j : Fin 3) (s : ℝ) {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      Pform G β (Ls j s z) ![Ls j s v, Ls j s w] = Pform G β z ![v, w])
    (hslice : ∀ {t : ℝ}, Real.pi < t → Pform G β (zSlice t) = 0)
    {z : C2} (hz : Real.pi < sqNorm z) : Pform G β z = 0 := by
  have hpos : 0 < sqNorm z := Real.pi_pos.trans hz
  obtain ⟨s₁, s₂, s₃, he⟩ := AHL2.GroupLeaves.euler_point hpos
  set z₀ := zSlice (sqNorm z) with hz₀
  have n0 : sqNorm z₀ = sqNorm z := sqNorm_slice hpos.le
  have n1 : Real.pi < sqNorm (Ls 2 s₃ z₀) := by rw [sqNorm_Ls, n0]; exact hz
  have n2 : Real.pi < sqNorm (Ls 1 s₂ (Ls 2 s₃ z₀)) := by rw [sqNorm_Ls]; exact n1
  have key : ∀ a b : C2, Pform G β z ![Ls 2 s₁ (Ls 1 s₂ (Ls 2 s₃ a)), Ls 2 s₁ (Ls 1 s₂ (Ls 2 s₃ b))]
      = 0 := by
    intro a b
    have c1 := hLs 2 s₁ n2 (Ls 1 s₂ (Ls 2 s₃ a)) (Ls 1 s₂ (Ls 2 s₃ b))
    have c2 := hLs 1 s₂ n1 (Ls 2 s₃ a) (Ls 2 s₃ b)
    have c3 := hLs 2 s₃ (by rw [n0]; exact hz : Real.pi < sqNorm z₀) a b
    rw [he] at c1
    rw [c1, c2, c3, hslice (n0 ▸ hz)]
    rfl
  apply alt2_ext
  intro v w
  have r := key (Ls 2 (-s₃) (Ls 1 (-s₂) (Ls 2 (-s₁) v))) (Ls 2 (-s₃) (Ls 1 (-s₂) (Ls 2 (-s₁) w)))
  simp only [AHL2.GroupLeaves.Ls_neg] at r
  simpa using r

end EinsteinSmallDiameter.AHL2.InvarianceIN3Aux1
