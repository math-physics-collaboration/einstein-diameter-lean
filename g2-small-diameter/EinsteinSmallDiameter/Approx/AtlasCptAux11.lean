import EinsteinSmallDiameter.Approx.AtlasCptAux10
import EinsteinSmallDiameter.Approx.AtlasCptAux9
import EinsteinSmallDiameter.Approx.VolumeBaseAux1
import EinsteinSmallDiameter.Approx.ReducedFarMid

/-!
# Core compact pieces: the finite cover of one member

`acpt_member_cover`: from `CptYData` for the package and the scales of one member, finitely many valid pieces covering the centres with
`r ≤ 3R/2` (for every `c₀` with `8 c₀ R₁' ≤ δmin`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Phi1RR2

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The point of `ℝ⁸` with coordinates `a` (`0..2`), `z` (`3..6`), `s` (`7`). -/
noncomputable def acptMk (a : E3) (z : E4) (s : ℝ) : E8 :=
  WithLp.toLp 2 (fun i : Fin 8 => if h : i.1 < 3 then a.ofLp ⟨i.1, h⟩ else if h2 : i.1 < 7 then z.ofLp ⟨i.1 - 3, by omega⟩ else s)

theorem acptMk_q03 (a : E3) (z : E4) (s : ℝ) : q03 (acptMk a z s) = a := by
  ext i; fin_cases i <;> simp [q03, acptMk]

theorem acptMk_q37 (a : E3) (z : E4) (s : ℝ) : q37 (acptMk a z s) = z := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [q37, acptMk]

theorem acptMk_7 (a : E3) (z : E4) (s : ℝ) : acptMk a z s 7 = s := by
  simp [acptMk]

/-- A finite `1`-net of the box `volBox3G`. -/
theorem acpt_box_net : ∃ S : Finset E3, ∀ n ∈ volBox3G, ∃ c ∈ S, ‖n - c‖ ≤ 1 := by
  have hsub : volBox3G ⊆ closedBall (0 : E3) 10 := by
    intro n hn
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hn
    rw [mem_closedBall_zero_iff]
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E3) 10)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨ht.toFinset, fun n hn => ?_⟩
  have := hcov (hsub hn)
  simp only [Set.mem_iUnion] at this
  obtain ⟨c, hc, hnc⟩ := this
  exact ⟨c, ht.mem_toFinset.2 hc, by rw [← dist_eq_norm]; exact (mem_ball.1 hnc).le.trans (by norm_num)⟩

/-- The four families as a function of `Fin 4`. -/
def acptFam : Fin 4 → Fam := ![Fam.F0, Fam.F3, Fam.F1, Fam.F2]

theorem acptFam_surj (F : Fam) : ∃ a, acptFam a = F := by
  cases F
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem acpt_nScale_zero (P : Params) (s : ℝ) : nScale P s 0 = 0 := by
  ext i; fin_cases i <;> simp [nScale]

theorem acpt_nMul_zero (a : E3) : nMul a 0 = a := by
  ext i; fin_cases i <;> simp [nMul]

theorem acpt_v03_zero : v03 0 = 0 := by
  ext i; simp [v03]

theorem acpt_v37_zero : v37 0 = 0 := by
  show v37 0 = (0 : EuclideanSpace ℝ (Fin 4))
  apply PiLp.ext; intro i; simp [v37]

theorem acpt_sqBall_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :
    sqBall r (0 : E) = 0 := by
  simp [sqBall]

end Approx
end EinsteinSmallDiameter
