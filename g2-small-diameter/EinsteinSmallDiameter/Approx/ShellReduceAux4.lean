import EinsteinSmallDiameter.Approx.ShellReduceAux3

/-!
# Bounds for all derivatives of an isometry (helper for `ShellReduce.lean`)

Existential version `JBe` of bounded jets, and `ode_jets`: the abstract transfer lemma in coordinates.
-/

open scoped ContDiff
open Filter Finset

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux

section JBe
variable {Θ : Type*} {D V W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem JB.congr {n : ℕ} {s : Set D} (hs : IsOpen s) {f g : D → V} {c : ℝ} (h : JB n s f c)
    (hfg : ∀ x ∈ s, f x = g x) : JB n s g c := by
  refine ⟨h.1.congr fun x hx ↦ (hfg x hx).symm, fun i hi x hx ↦ ?_⟩
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) i hs hx
  have e2 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) i hs hx
  have e3 := iteratedFDerivWithin_congr (𝕜 := ℝ) (f₁ := g) (f := f) (s := s) (fun y hy ↦ (hfg y hy).symm) hx i
  rw [← e1, e3, e2]
  exact h.2 i hi x hx

/-- Bounded jets with a bound that is uniform over a family `θ ∈ Θ` of functions and open sets. -/
def UJ (n : ℕ) (S : Θ → Set D) (f : Θ → D → V) : Prop := ∃ c, 0 ≤ c ∧ ∀ θ, JB n (S θ) (f θ) c

variable {S : Θ → Set D}

theorem UJ.congr {n : ℕ} (hs : ∀ θ, IsOpen (S θ)) {f g : Θ → D → V} (h : UJ n S f)
    (hfg : ∀ θ, ∀ x ∈ S θ, f θ x = g θ x) : UJ n S g := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun θ ↦ (h θ).congr (hs θ) (hfg θ)⟩

theorem UJ.mono {n m : ℕ} {f : Θ → D → V} (h : UJ n S f) (hn : m ≤ n) : UJ m S f := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun θ ↦ (h θ).mono hn le_rfl⟩

theorem UJ.add {n : ℕ} (hs : ∀ θ, IsOpen (S θ)) {f g : Θ → D → V} (hf : UJ n S f) (hg : UJ n S g) :
    UJ n S (fun θ x ↦ f θ x + g θ x) := by
  obtain ⟨c₁, h1, hf⟩ := hf
  obtain ⟨c₂, h2, hg⟩ := hg
  exact ⟨c₁ + c₂, by positivity, fun θ ↦ (hf θ).add (hs θ) (hg θ)⟩

theorem UJ.sub {n : ℕ} (hs : ∀ θ, IsOpen (S θ)) {f g : Θ → D → V} (hf : UJ n S f) (hg : UJ n S g) :
    UJ n S (fun θ x ↦ f θ x - g θ x) := by
  obtain ⟨c₁, h1, hf⟩ := hf
  obtain ⟨c₂, h2, hg⟩ := hg
  exact ⟨c₁ + c₂, by positivity, fun θ ↦ (hf θ).sub (hs θ) (hg θ)⟩

theorem UJ.smul {n : ℕ} (hs : ∀ θ, IsOpen (S θ)) {f : Θ → D → V} (hf : UJ n S f) (a : ℝ) :
    UJ n S (fun θ x ↦ a • f θ x) := by
  obtain ⟨c, h1, hf⟩ := hf
  exact ⟨|a| * c, by positivity, fun θ ↦ (hf θ).smul_const (hs θ) a⟩

theorem UJ.mul {n : ℕ} (hs : ∀ θ, IsOpen (S θ)) {f g : Θ → D → ℝ} (hf : UJ n S f) (hg : UJ n S g) :
    UJ n S (fun θ x ↦ f θ x * g θ x) := by
  obtain ⟨c₁, h1, hf⟩ := hf
  obtain ⟨c₂, h2, hg⟩ := hg
  exact ⟨_, by positivity, fun θ ↦ (hf θ).bilin (hs θ) h1 h2 (ContinuousLinearMap.mul ℝ ℝ) (hg θ)⟩

theorem UJ.sum {ι : Type*} {n : ℕ} (hs : ∀ θ, IsOpen (S θ)) (u : Finset ι) {f : ι → Θ → D → V}
    (h : ∀ i ∈ u, UJ n S (f i)) : UJ n S (fun θ x ↦ ∑ i ∈ u, f i θ x) := by
  choose! c hc0 hc using h
  exact ⟨∑ i ∈ u, c i, Finset.sum_nonneg fun i hi ↦ hc0 i hi, fun θ ↦
    JB.sum (hs θ) u fun i hi ↦ hc i hi θ⟩

theorem UJ.partial {n : ℕ} (hs : ∀ θ, IsOpen (S θ)) {f : Θ → D → ℝ} (hf : UJ (n + 1) S f) (v : D) :
    UJ n S (fun θ x ↦ _root_.fderiv ℝ (f θ) x v) := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨‖v‖ * c, by positivity, fun θ ↦ (hf θ).partial (hs θ) hc v⟩

theorem UJ.comp {n : ℕ} {T : Θ → Set V} (hs : ∀ θ, IsOpen (S θ)) (ht : ∀ θ, IsOpen (T θ))
    {g : Θ → V → ℝ} {f : Θ → D → V} (hg : UJ n T g) (hf : UJ n S f)
    (hmaps : ∀ θ, Set.MapsTo (f θ) (S θ) (T θ)) :
    UJ n S (fun θ x ↦ g θ (f θ x)) := by
  obtain ⟨C, hC0, hg⟩ := hg
  obtain ⟨d, hd0, hf⟩ := hf
  exact ⟨_, by positivity, fun θ ↦ JB.comp (hs θ) (ht θ) (hg θ).1 (hf θ) (hmaps θ) hC0
    fun x hx i hi ↦ (hg θ).2 i hi _ (hmaps θ hx)⟩

end JBe


section Jets
variable {Θ : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

theorem contDiffOn_of_top {f : E → ℝ} {s : Set E} (h : ContDiffOn ℝ ∞ f s) (n : ℕ) : ContDiffOn ℝ n f s :=
  h.of_le (by exact_mod_cast le_top)

theorem JB0_of_bound {s : Set E} {f : E → ℝ} {c : ℝ} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, |f x| ≤ c) : JB 0 s f c := by
  refine ⟨by simpa using hf, fun i hi x hx ↦ ?_⟩
  have : i = 0 := by omega
  subst this
  simpa using h x hx

/-- **The isometry transfer lemma in coordinates, uniform over a family of data.** -/
theorem ode_jets (b : OrthonormalBasis ι ℝ E) {s t : Θ → Set E} (hs : ∀ θ, IsOpen (s θ))
    (ht : ∀ θ, IsOpen (t θ)) {τ : Θ → E → E}
    (hτ : ∀ θ, ContDiffOn ℝ ∞ (τ θ) (s θ)) (hmap : ∀ θ, Set.MapsTo (τ θ) (s θ) (t θ))
    {g1 g2 n : Θ → ι → ι → E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg1 : ∀ θ i j, JB 3 (s θ) (g1 θ i j) c) (hg2 : ∀ θ a d, JB 3 (t θ) (g2 θ a d) c)
    (hn : ∀ θ i j, JB 2 (s θ) (n θ i j) c) (hsym2 : ∀ θ a d y, g2 θ a d y = g2 θ d a y)
    (H1 : ∀ θ, ∀ x ∈ s θ, ∀ i j, g1 θ i j x =
      ∑ a, ∑ d, g2 θ a d (τ θ x) * Tc b (τ θ) a i x * Tc b (τ θ) d j x)
    (hN : ∀ θ, ∀ x ∈ s θ, ∀ j l, ∑ m, g1 θ j m x * n θ m l x = if j = l then 1 else 0)
    (hτ0 : ∀ θ, ∀ x ∈ s θ, ∀ a, |inner ℝ (b a) (τ θ x)| ≤ c)
    (hT0 : ∀ θ, ∀ x ∈ s θ, ∀ a i, |Tc b (τ θ) a i x| ≤ c) :
    ∃ C, 0 ≤ C ∧ ∀ θ a, JB 4 (s θ) (fun x ↦ inner ℝ (b a) (τ θ x)) C := by
  have hτa_cd : ∀ θ a, ContDiffOn ℝ ∞ (fun x ↦ inner ℝ (b a) (τ θ x)) (s θ) := fun θ a ↦
    (innerSL ℝ (b a)).contDiff.comp_contDiffOn (hτ θ)
  have hTc_cd : ∀ θ a i, ContDiffOn ℝ ∞ (Tc b (τ θ) a i) (s θ) := fun θ a i x hx ↦
    (Tc_contDiffAt ((hτ θ).contDiffAt ((hs θ).mem_nhds hx)) a i).contDiffWithinAt
  -- base case
  have base : ∃ C, 0 ≤ C ∧ ∀ θ a, JB 1 (s θ) (fun x ↦ inner ℝ (b a) (τ θ x)) C := by
    refine ⟨max (∑ i : ι, c * ‖innerSL ℝ (b i)‖) c, le_trans hc (le_max_right _ _), fun θ a ↦ ?_⟩
    have h1 : ∀ i, JB 0 (s θ) (fun x ↦ _root_.fderiv ℝ (fun x ↦ inner ℝ (b a) (τ θ x)) x (b i)) c :=
      fun i ↦ JB0_of_bound (hTc_cd θ a i).continuousOn (fun x hx ↦ hT0 θ x hx a i)
    have hder := JB.of_partials (hs θ) b (f := fun x ↦ inner ℝ (b a) (τ θ x)) (n := 0)
      (c := fun _ ↦ c) (fun _ ↦ hc) h1
    exact JB.of_fderiv (hs θ) (contDiffOn_of_top (hτa_cd θ a) 1) (fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hτ0 θ x hx a) hder
  have step : ∀ m : ℕ, m ≤ 2 → (∃ C, 0 ≤ C ∧ ∀ θ a, JB (m + 1) (s θ) (fun x ↦ inner ℝ (b a) (τ θ x)) C) →
      ∃ C, 0 ≤ C ∧ ∀ θ a, JB (m + 2) (s θ) (fun x ↦ inner ℝ (b a) (τ θ x)) C := by
    rintro m hm ⟨C, hC, h⟩
    have hτv : UJ (m + 1) s τ :=
      ⟨_, Finset.sum_nonneg fun _ _ ↦ hC, fun θ ↦
        JB.of_components (hs θ) b (c := fun _ ↦ C) (fun _ ↦ hC) (fun a ↦ h θ a)⟩
    have hTe : ∀ a i, UJ m s (fun θ ↦ Tc b (τ θ) a i) := fun a i ↦
      UJ.partial hs (f := fun θ x ↦ inner ℝ (b a) (τ θ x)) ⟨C, hC, fun θ ↦ h θ a⟩ (b i)
    have hD2 : ∀ a d e', UJ m s (fun θ x ↦ _root_.fderiv ℝ (g2 θ a d) (τ θ x) (b e')) := by
      intro a d e'
      have hh : UJ m t (fun θ y ↦ _root_.fderiv ℝ (g2 θ a d) y (b e')) :=
        ((UJ.partial ht (f := fun θ ↦ g2 θ a d) ⟨c, hc, fun θ ↦ hg2 θ a d⟩ (b e')).mono hm)
      exact UJ.comp hs ht hh (hτv.mono (by omega)) hmap
    have hQ : ∀ k i j, UJ m s (fun θ ↦ Qf b (τ θ) (g1 θ) (g2 θ) k i j) := by
      intro k i j
      unfold Qf
      refine UJ.sub hs ?_ ?_
      · exact (UJ.partial hs (f := fun θ ↦ g1 θ i j) ⟨c, hc, fun θ ↦ hg1 θ i j⟩ (b k)).mono hm
      · refine UJ.sum hs _ fun a' _ ↦ UJ.sum hs _ fun b' _ ↦ UJ.sum hs _ fun c' _ ↦ ?_
        exact UJ.mul hs (UJ.mul hs (UJ.mul hs (hD2 a' b' c') (hTe c' k)) (hTe a' i)) (hTe b' j)
    have hY : ∀ k i m', UJ m s (fun θ ↦ Yf b (τ θ) (g1 θ) (g2 θ) k i m') := by
      intro k i m'
      have := UJ.smul hs (UJ.sub hs (UJ.add hs (hQ k i m') (hQ i k m')) (hQ m' k i)) (1 / 2 : ℝ)
      exact this.congr hs (fun θ x _ ↦ by simp [Yf, smul_eq_mul])
    have hS : ∀ a i k, UJ m s (fun θ x ↦ _root_.fderiv ℝ (Tc b (τ θ) a i) x (b k)) := by
      intro a i k
      have : UJ m s (fun θ x ↦ ∑ l, ∑ m', Tc b (τ θ) a l x * n θ l m' x * Yf b (τ θ) (g1 θ) (g2 θ) k i m' x) :=
        UJ.sum hs _ fun l _ ↦ UJ.sum hs _ fun m' _ ↦
          UJ.mul hs (UJ.mul hs (hTe a l) (UJ.mono ⟨c, hc, fun θ ↦ hn θ l m'⟩ hm)) (hY k i m')
      exact this.congr hs fun θ x hx ↦
        (ode_pt (hs θ) (ht θ) (hτ θ) (hmap θ) (fun a d ↦ (hg2 θ a d).1) (hsym2 θ) (H1 θ) (hN θ) hx a i k).symm
    have hTc1 : ∀ a i, ∃ C', 0 ≤ C' ∧ ∀ θ, JB (m + 1) (s θ) (Tc b (τ θ) a i) C' := by
      intro a i
      choose cc hcc0 hcc using fun k ↦ hS a i k
      refine ⟨max (∑ k, cc k * ‖innerSL ℝ (b k)‖) c, le_trans hc (le_max_right _ _), fun θ ↦ ?_⟩
      have hder := JB.of_partials (hs θ) b (f := Tc b (τ θ) a i) (n := m) hcc0 (fun k ↦ hcc k θ)
      exact JB.of_fderiv (hs θ) (contDiffOn_of_top (hTc_cd θ a i) (m + 1))
        (fun x hx ↦ by simpa [Real.norm_eq_abs] using hT0 θ x hx a i) hder
    have hfin : ∀ a, ∃ C', 0 ≤ C' ∧ ∀ θ, JB (m + 2) (s θ) (fun x ↦ inner ℝ (b a) (τ θ x)) C' := by
      intro a
      choose cc hcc0 hcc using fun i ↦ hTc1 a i
      refine ⟨max (∑ i, cc i * ‖innerSL ℝ (b i)‖) c, le_trans hc (le_max_right _ _), fun θ ↦ ?_⟩
      have hder := JB.of_partials (hs θ) b (f := fun x ↦ inner ℝ (b a) (τ θ x)) (n := m + 1)
        hcc0 (fun i ↦ hcc i θ)
      exact JB.of_fderiv (hs θ) (contDiffOn_of_top (hτa_cd θ a) (m + 2))
        (fun x hx ↦ by simpa [Real.norm_eq_abs] using hτ0 θ x hx a) hder
    choose Ca hCa0 hCa using hfin
    refine ⟨∑ a, Ca a, Finset.sum_nonneg fun a _ ↦ hCa0 a, fun θ a ↦ (hCa a θ).mono le_rfl ?_⟩
    exact Finset.single_le_sum (f := Ca) (fun j _ ↦ hCa0 j) (Finset.mem_univ a)
  obtain ⟨C1, h1⟩ := base
  obtain ⟨C2, h2⟩ := step 0 (by norm_num) ⟨C1, h1⟩
  obtain ⟨C3, h3⟩ := step 1 (by norm_num) ⟨C2, h2⟩
  exact step 2 (by norm_num) ⟨C3, h3⟩

end Jets

end ShellReduceAux
end Approx
end EinsteinSmallDiameter
