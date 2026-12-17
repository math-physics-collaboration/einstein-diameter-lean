import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux8

/-!
# Stage H6: the rotation constant `c` is `0 mod 2π`

`nph4_rotation_trivial'`: the statement of `nph2_rotation_trivial` with the extra hypotheses `hodd`, `hdA` of the radial gauge (they are needed by the
half-bundle chart). Proof: `C.lift = rot_{τ₀} dbl(Ψ, Ψ')` (`nph4_chart_eq_dbl`), `dbl_pi`, the constant `a` of `nph4_const_half` on both slots
(`σπσ π₀⁻¹ = π₀⁻¹ π`, `nph8_comm`, `nph8_sigma_comm`), `dbl_eq`, then `rot_free`.
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel
namespace NPH4

theorem nph8_sigma_comm {g : Equiv.Perm H} (hg : g ∈ coreGroup) : sigma * g = g * sigma := by
  refine Equiv.ext fun y => ?_
  obtain ⟨a, b, c, x4, x5, x6, rfl⟩ : ∃ a b c x4 x5 x6 : ℝ, y = prodChart a b c x4 x5 x6 :=
    ⟨_, _, _, _, _, _, (prodChart_prodChartInv y).symm⟩
  have h1 := stab_prodChart hg (WithLp.toLp 2 ![a, b, c]) x4 x5 x6
  have h2 := stab_prodChart hg (WithLp.toLp 2 ![a, b, c]) (-x4) (-x5) (-x6)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  show sigma (g (prodChart a b c x4 x5 x6)) = g (sigma (prodChart a b c x4 x5 x6))
  rw [sigma_prodChart, h1, sigma_prodChart, h2]
  congr 1 <;> ring

theorem nph8_comm {Gp : Type*} [Group Gp] (s Φ g : Gp) (hs : s * s = 1) (hg : g * s = s * g) :
    s * (Φ * g * Φ⁻¹) * s⁻¹ * ((Φ * s * Φ⁻¹) * s)⁻¹ = ((Φ * s * Φ⁻¹) * s)⁻¹ * (Φ * g * Φ⁻¹) := by
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hbi : (Φ * s * Φ⁻¹)⁻¹ = Φ * s * Φ⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, hsi]; simp [mul_assoc]
  have hab : (Φ * g * Φ⁻¹) * (Φ * s * Φ⁻¹) = (Φ * s * Φ⁻¹) * (Φ * g * Φ⁻¹) := by
    calc (Φ * g * Φ⁻¹) * (Φ * s * Φ⁻¹) = Φ * (g * s) * Φ⁻¹ := by group
      _ = Φ * (s * g) * Φ⁻¹ := by rw [hg]
      _ = _ := by group
  rw [mul_inv_rev, hsi, hbi]
  generalize Φ * g * Φ⁻¹ = a at *
  generalize Φ * s * Φ⁻¹ = b at *
  calc s * a * s * (s * b) = s * a * (s * s) * b := by group
    _ = s * (a * b) := by rw [hs]; group
    _ = s * (b * a) := by rw [hab]
    _ = _ := by group


/-- The reflection of the base plane of `Fm`, with its explicit formula `Φ_F σ Φ_F⁻¹` (copy of `exists_reflection`). -/
theorem nph8_reflection (P : Params) (Fm : Fam) :
    ∃ g : Pihat, g.1 = Phi Fm * sigma * (Phi Fm)⁻¹ ∧ wPihat g = -1 ∧
      ∀ n X : E3, g.1 (chartF P Fm n X) = chartF P Fm n (-X) := by
  have hmem : Phi Fm * sigma * (Phi Fm)⁻¹ ∈ Pihat := nearPlane_phiConj_mem sigmaHat.2 Fm
  refine ⟨⟨_, hmem⟩, rfl, ?_, fun n X => ?_⟩
  · have hn : Phi Fm * sigma * (Phi Fm)⁻¹ ∉ Pi := by
      intro h
      apply sigma_not_mem_Pi
      have := nearPlane_phiConj_mem_Pi h Fm
      simpa [mul_assoc] using this
    simp [wPihat, hn]
  · show (Phi Fm * sigma * (Phi Fm)⁻¹) (Phi Fm _) = Phi Fm _
    have h1 : ∀ y : H, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, sigma_prodChart]
    congr 1
    simp [neg_div]

/-- **H6: the sign `χ = +1`** (statement of `nph2_rotation_trivial` with the extra hypotheses `hodd`, `hdA` on the radial gauge; `hσ`, `hcl`,
`hmono` are not needed). -/
theorem nph4_rotation_trivial' (P : Params) {half F' : Form2} (DB : DoubledBulk P half F')
    (hhalf : F' = (2 : ℝ) • half) (heq : FormEquivariant F')
    (C : PreChart P DB.D) (Fm : Fam)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ (C.A Fm) p u v - fderiv ℝ (C.A Fm) p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v)
    (g : coreGroup) (L : C2 →L[ℝ] C2)
    (hL1 : ∀ z, sqNorm (L z) = sqNorm z) (hL2 : ∀ z, L (Complex.I • z) = Complex.I • L z)
    (hL3 : ∀ z, L (Jq z) = Jq (L z))
    (hL4 : ∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (h : Pihat) (hh : h.1 = Phi Fm * g.1 * (Phi Fm)⁻¹) (c : ℝ)
    (hc : ∀ q ∈ tubeDom P, DB.D.lift h (C.lift Fm q) = DB.D.rot c (C.lift Fm (coreN g.1 q.1, L q.2))) :
    ∃ n : ℤ, c = 2 * Real.pi * n := by
  have hS := npd_isOpen_tubeDom P
  obtain ⟨Ψ, hΨ, -⟩ := nph4_exists_lift_half P DB hhalf (C.A Fm) (C.A_smooth Fm) Fm hdA
  obtain ⟨gF, hgFe, hwF, hgF⟩ := nph8_reflection P Fm
  obtain ⟨π₀, hπ₀⟩ := nph4_exists_pi0 hwF
  obtain ⟨τ₀, hτ⟩ := nph4_chart_eq_dbl P DB C Fm hodd hΨ gF hwF hgF π₀ hπ₀
  have hhPi : h.1 ∈ Pi := by rw [hh]; exact nph4_phiConj_mem_Pi g.2.1 Fm
  let π : Pi := ⟨h.1, hhPi⟩
  have hπh : piHat π = h := Subtype.ext rfl
  have hπ : π.1 = Phi Fm * g.1 * (Phi Fm)⁻¹ := hh
  have hw : ((wPihat h : ℤ) : ℝ) = 1 := by
    have : wPihat h = 1 := by simp [wPihat, hhPi]
    rw [this]; simp
  have hodd2 : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 →
      ((1 / 2 : ℝ) • C.A Fm) (n, -X) (w.1, -w.2) = - ((1 / 2 : ℝ) • C.A Fm) (n, X) w := by
    intro n X w hX
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, hodd n X w hX]
    ring
  obtain ⟨a, ha⟩ := nph4_const_half P DB.D₂ ((1 / 2 : ℝ) • C.A Fm) ((C.A_smooth Fm).const_smul (1 / 2 : ℝ))
    (fun n X => by simp [C.A_radial Fm n X]) hodd2 Fm (nph4_half_curv P hhalf (C.A Fm) (C.A_smooth Fm) Fm hdA)
    (nph4_half_invariant hhalf heq) hΨ g L hL1 hL2 hL4 π hπ
  -- commutation `σπσ π₀⁻¹ = π₀⁻¹ π`
  have hcomm : sigmaConj π * π₀⁻¹ = π₀⁻¹ * π := by
    apply Subtype.ext
    have h0 : π₀.1 = gF.1 * sigma := congrArg Subtype.val hπ₀
    show sigma * π.1 * sigma⁻¹ * (π₀.1)⁻¹ = (π₀.1)⁻¹ * π.1
    rw [h0, hπ, hgFe]
    exact nph8_comm sigma (Phi Fm) g.1 lem_free_sigma.1 (nph8_sigma_comm g.2).symm
  have hψmaps : ∀ q ∈ tubeDom P, (coreN g.1 q.1, L q.2) ∈ tubeDom P := by
    intro q hq
    refine ⟨?_, ?_⟩
    · show 0 < sqNorm (L q.2); rw [hL1]; exact hq.1
    · show P.gs * sqNorm (L q.2) < P.r1; rw [hL1]; exact hq.2
  have hrotc : ∀ (a : ℝ) {x y : DB.D₂.P}, DblCompat DB.D₂ x y → DblCompat DB.D₂ (DB.D₂.rot a x) (DB.D₂.rot a y) := by
    intro a x y hxy
    unfold DblCompat at *
    rw [DB.D₂.proj_rot, DB.D₂.proj_rot]; exact hxy
  have key : ∀ q ∈ tubeDom P, DB.D.lift h (C.lift Fm q) = C.lift Fm (coreN g.1 q.1, L q.2) := by
    intro q hq
    have hψq := hψmaps q hq
    have hcq := nph4_second_proj P DB.D₂ Fm hΨ gF hwF hgF π₀ hπ₀ hq
    have hcψ := nph4_second_proj P DB.D₂ Fm hΨ gF hwF hgF π₀ hπ₀ hψq
    have e1 := ha q hq
    have e2 : DB.D₂.lift π (Ψ (q.1, Jq q.2)) = DB.D₂.rot a (Ψ (coreN g.1 q.1, L (Jq q.2))) :=
      ha (q.1, Jq q.2) (npd_Jf_maps P hq)
    have e3 : DB.D₂.lift (sigmaConj π) (DB.D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))) =
        DB.D₂.rot a (DB.D₂.lift π₀⁻¹ (Ψ (coreN g.1 q.1, Jq (L q.2)))) := by
      rw [← DB.D₂.lift_mul, hcomm, DB.D₂.lift_mul]
      show DB.D₂.lift π₀⁻¹ (DB.D₂.lift π (Ψ (q.1, Jq q.2))) = _
      rw [e2, DB.D₂.lift_rot, hL3]
      simp
    have e4 : DB.D.lift (piHat π) (DB.dbl (Ψ q) (DB.D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2)))) =
        DB.dbl (Ψ (coreN g.1 q.1, L q.2)) (DB.D₂.lift π₀⁻¹ (Ψ ((coreN g.1 q.1, L q.2).1, Jq (coreN g.1 q.1, L q.2).2))) := by
      rw [DB.dbl_pi π _ _ hcq, e1, e3]
      exact ((DB.dbl_eq _ _ _ _ hcψ (hrotc a hcψ)).2 ⟨a, rfl, rfl⟩).symm
    rw [hτ q hq, DB.D.lift_rot, hw, one_mul, ← hπh, e4, ← hτ _ hψq]
  obtain ⟨q0, hq0⟩ := nph_tube_nonempty P
  have h1 := hc q0 hq0
  rw [key q0 hq0] at h1
  exact DB.D.rot_free c _ h1.symm

end NPH4
end EinsteinSmallDiameter.Construction.PrequantumCert
