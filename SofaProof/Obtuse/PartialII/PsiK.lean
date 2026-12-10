import SofaProof.Obtuse.PartialII.PsiKSplit

/-!
# Theorem 17.7.3 for a partial turn: `Ψ_ϰ ≤ 0` on `𝒴_ϰ`

`psiKNonpos : PsiKNonpos`. For `y ∈ 𝒴_ϰ` with endpoint coordinates `x₀ = y₁(0)` and
`x₁ = y₁(ϰ) cos ε − y₂(ϰ) sin ε`, let `y_e` be the two-mode stationary curve with the same
endpoints (`PsiKMode`) and `η = y − y_e`. Then `Ψ_ϰ(y) = Ψ_ϰ(η) + Ψ_ϰ(y_e)` (`integral_splitK`,
the tip terms agree), `Ψ_ϰ(η) ≤ 0` by Lemma 17.7.1 applied to the extension of `η` by zero
(`psiK_closed_nonpos`), and `Ψ_ϰ(y_e) ≤ 0` by the explicit value (17.19) and the signs of
Lemma 17.7.2 (`psiK_YK_nonpos`).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set

namespace PartialQ

open Concavity

/-- **Theorem 17.7.3** (concavity for partial turns), the inequality `Ψ_ϰ ≤ 0` on `𝒴_ϰ`. -/
theorem psiKNonpos : PsiKNonpos := by
  intro θ h0 h1 ε hε0 hε1 y1 y2 l1 l2 a2 b2
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hκ0 : 0 ≤ π - θ - ε := by linarith
  set κ := π - θ - ε with hκ
  set x0 := y1 0 with hx0
  set x1 := y1 κ * cos ε - y2 κ * sin ε with hx1
  obtain ⟨e1, e2⟩ := YK_end h0 h1 hε0 hε1 x0 x1
  set P := PK θ ε x0 x1 with hP
  set P2 := P2K θ ε x0 x1 with hP2
  set Y1 := YK1 θ ε P P2 x0 with hY1
  set Y2 := YK2 θ ε P P2 with hY2
  have lY1 : LipI κ Y1 := LipI.of_contDiff (contDiff_YK1 h P P2 x0)
  have lY2 : LipI κ Y2 := LipI.of_contDiff (contDiff_YK2 h P P2)
  have Y10 : Y1 0 = x0 := by simp [hY1, YK1]
  have Y20 : Y2 0 = 0 := by simp [hY2, YK2]
  have py := sin_sq_add_cos_sq ε
  have z10 : y1 0 - Y1 0 = 0 := by rw [Y10]; ring
  have z20 : y2 0 - Y2 0 = 0 := by rw [Y20, a2]; ring
  have z1k : y1 κ - Y1 κ = 0 := by
    rw [e1, hx1]; linear_combination (sin ε) * b2 - (y1 κ) * py
  have z2k : y2 κ - Y2 κ = 0 := by
    rw [e2, hx1]; linear_combination (cos ε) * b2 - (y2 κ) * py
  have hsplit := integral_splitK (ε := ε) h hκ0 P P2 x0 l1 l2 z10 z20 z1k z2k
  have lη1 : LipI κ (fun t => y1 t - Y1 t) := l1.sub lY1
  have lη2 : LipI κ (fun t => y2 t - Y2 t) := l2.sub lY2
  have hη := psiK_closed_nonpos h0 h1 hε0.le hε1 lη1 lη2 z10 z20 z1k z2k
  have hYe := psiK_YK_nonpos h0 h1 hε0 hε1 x0 x1
  rw [psiK_eq_integral hκ0 lη1 lη2, z10, z1k, z2k] at hη
  rw [psiK_eq_integral hκ0 lY1 lY2, Y10, e1, e2] at hYe
  rw [psiK_eq_integral hκ0 l1 l2, hsplit]
  have ht : x1 * cos ε * cos ε - -(x1 * sin ε) * sin ε = x1 := by
    linear_combination x1 * py
  rw [ht] at hYe
  have ht0 : tipCost θ ε 0 (0 * cos ε - 0 * sin ε) = 0 := by simp [tipCost]
  rw [ht0] at hη
  linarith

end PartialQ

end AngledSofa.Obtuse
