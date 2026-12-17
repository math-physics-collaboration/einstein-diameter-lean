import EinsteinSmallDiameter.Elliptic.LocalSystemsAux3
open scoped BesselPotentialSpace SchwartzMap ContDiff Distributions Manifold LineDeriv RealInnerProductSpace
namespace EinsteinSmallDiameter.Elliptic
open TauCeti MeasureTheory Filter Topology Metric Set

section Step1
variable {n N r : ℕ} {Ω : TopologicalSpace.Opens (CoordinateSpace n)}

/-- Existence of the test function `D f` (a differential operator does not enlarge supports). -/
theorem exists_testFunction_eq_apply
    {D : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯}
    (hD : D ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (φ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) (hf : ⇑f = φ) :
    ∃ ψ : 𝓓(Ω, ℝ), ⇑ψ = D f := by
  have hsub : tsupport (D f) ⊆ tsupport φ := by
    have := tsupport_differentialOperators_apply_subset hD f
    rwa [show (f : CoordinateSpace n → ℝ) = φ from hf] at this
  refine ⟨⟨D f, contMDiff_iff_contDiff.1 (D f).contMDiff, ?_, hsub.trans φ.tsupport_subset⟩, rfl⟩
  exact IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) hsub


theorem matrix_main (hn : 0 < n)
    (D : Fin N → Fin N → (C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯))
    (hD : ∀ j i, D j i ∈ TauCeti.differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ r)
    (S R : Fin N → 𝓓'(Ω, ℂ))
    (hR : ∀ (i : Fin N) (φ : 𝓓(Ω, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
      (ψ : Fin N → 𝓓(Ω, ℝ)), ⇑f = φ → (∀ j, ⇑(ψ j) = D j i f) → R i φ = ∑ j, S j (ψ j))
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ : CoordinateSpace n, ξ ≠ 0 → (Matrix.of fun j i => TauCeti.smoothPrincipalSymbol
      𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D j i, hD j i⟩
      (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).det ≠ 0)
    (h : ∀ i, (R i).IsLocallySobolevAt s x) : ∀ j, (S j).IsLocallySobolevAt (s + r) x := by
  classical
  choose ι t k v g hg hkr hpr hRep using fun p : Fin N × Fin N =>
    Distribution.exists_eq_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_mem_differentialOperators
      (hD p.1 p.2)
  -- the transposed entry `S j ∘ D j i`
  set Rp : Fin N × Fin N → 𝓓'(Ω, ℂ) := fun p => ∑ a ∈ t p, (1 : ℂ) •
    Distribution.smulLeftCLM (hg p a) (∂^{v p a} (S p.1)) with hRp
  have hRp_prop : ∀ (p : Fin N × Fin N) (φ ψ : 𝓓(Ω, ℝ))
      (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯), ⇑f = φ → ⇑ψ = D p.1 p.2 f →
      Rp p φ = S p.1 ψ := by
    intro p φ ψ f hf hψ
    obtain ⟨R0, hR0, -⟩ :=
      Distribution.exists_forall_apply_eq_and_isMicrolocallySmoothAt_of_mem_differentialOperators
        (hD p.1 p.2) (S p.1)
    have e : Rp p = R0 := (hRep p Ω (S p.1) R0 hR0).symm
    rw [e]
    exact hR0 φ ψ f hf hψ
  have hRsum : ∀ i, R i = ∑ j, Rp (j, i) := by
    intro i
    ext φ
    let f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
      ⟨φ, contMDiff_iff_contDiff.2 φ.contDiff⟩
    choose ψ hψ using fun j => exists_testFunction_eq_apply (hD j i) φ f rfl
    rw [hR i φ f ψ rfl hψ, _root_.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (hRp_prop (j, i) φ (ψ j) f rfl (hψ j)).symm
  set s' : Finset (Σ p : Fin N × Fin N, ι p) := Finset.univ.sigma t with hs'
  set k' : (Σ p : Fin N × Fin N, ι p) → ℕ := fun q => k q.1 q.2 with hk'def
  set m' : ∀ q : (Σ p : Fin N × Fin N, ι p), Fin (k' q) → CoordinateSpace n :=
    fun q => v q.1 q.2 with hm'
  set c' : Fin N → Fin N → (Σ p : Fin N × Fin N, ι p) → ℂ :=
    fun i j q => if q.1 = (i, j) then 1 else 0 with hc'
  set g' : Fin N → Fin N → (Σ p : Fin N × Fin N, ι p) → CoordinateSpace n → ℝ :=
    fun _ _ q => g q.1 q.2 with hg'def
  have hg' : ∀ i j q, ContDiff ℝ ∞ (g' i j q) := fun i j q => hg q.1 q.2
  have hk' : ∀ q ∈ s', k' q ≤ r := fun q hq => hkr q.1 q.2 (Finset.mem_sigma.1 hq).2
  have hPT : ∀ j, ∑ i, ∑ a ∈ s', c' i j a • Distribution.smulLeftCLM (hg' i j a)
      (∂^{m' a} (S i)) = R j := by
    intro j
    rw [hRsum j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs', Finset.sum_sigma, Finset.sum_eq_single (i, j)]
    · simp [hRp, hc', hm']
    
    · intro p _ hp
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : c' i j ⟨p, a⟩ = 0 := by simp [hc', hp]
      rw [h0]; ext φ; simp
    · simp
  have hent : ∀ (ξ : CoordinateSpace n) (i j : Fin N),
      sysMat s' m' r (fun p y => c' p.1 p.2.1 p.2.2 * (g' p.1 p.2.1 p.2.2 y : ℂ)) x ξ i j =
        (-1 : ℂ) ^ r * (TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
          BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
            (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) : ℂ) := by
    intro ξ i j
    have h1 := hpr (i, j) x ξ
    rw [principalSymbol_def, constCoeffPrincipalSymbol_def] at h1
    have h2 : ((((-1 : ℝ) ^ r * TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
          BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
            (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ r * (TauCeti.smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
          BoundarylessManifold.isInteriorPoint ⟨D i j, hD i j⟩
            (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ) : ℂ) := by push_cast; ring
    rw [← h2, ← h1]
    simp only [sysMat, Matrix.of_apply, constCoeffPrincipalSymbol_def, hs', Finset.sum_filter,
      Finset.sum_sigma]
    rw [Finset.sum_eq_single (i, j)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [hc', hk'def, hg'def, hm']
      rfl
    · intro p _ hp
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [hc', hp]
    · simp
  have hσ' : ∀ ξ, ξ ≠ 0 → (sysMat s' m' r
      (fun p y => c' p.1 p.2.1 p.2.2 * (g' p.1 p.2.1 p.2.2 y : ℂ)) x ξ).det ≠ 0 := by
    intro ξ hξ
    have hmat : sysMat s' m' r (fun p y => c' p.1 p.2.1 p.2.2 * (g' p.1 p.2.1 p.2.2 y : ℂ)) x ξ =
        ((-1 : ℂ) ^ r) • (Matrix.of fun j i => TauCeti.smoothPrincipalSymbol
          𝓘(ℝ, CoordinateSpace n) (x := x) BoundarylessManifold.isInteriorPoint ⟨D j i, hD j i⟩
          (innerSL ℝ ξ : CoordinateSpace n →L[ℝ] ℝ)).map (algebraMap ℝ ℂ) := by
      ext i j
      rw [hent]
      simp
    rw [hmat, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
      ((map_ne_zero (algebraMap ℝ ℂ)).2 (hσ ξ hξ))
  exact isLocallySobolevAt_of_sum_sum s' m' hk' hg' S (σ := s) hσ'
    (fun j => by rw [hPT j]; exact h j)

end Step1
end EinsteinSmallDiameter.Elliptic
