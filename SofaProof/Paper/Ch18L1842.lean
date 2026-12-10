import SofaProof.Obtuse.PartialII.PsiK

/-!
# Lemma 18.4.2: strict concavity for a partial turn

For `π/2 < θ < π`, `0 < ε < γ = π − θ` and `ϰ = γ − ε`, homogeneous data `L = (a, b)` on
`[0, ϰ]` with `a(ϰ) = b(0) = 0` determine the corner `y_L = (a v₂ − b v₁)/s`, the wall arcs
`A = a e₁ + a' v₁`, `C = b e₂ + b' v₂` and the tip `V`. The homogeneous quadratic part
`Q₂^ϰ(L)` is the signed area `J(Γ_L)` of the closed curve
`y_L → 0 → C(0) → C → V → A(0) → A → 0 → y_L(0)` (Section 18.4, with `P^±` replaced by `0`).

* `q2K_eq_psiK`: `Q₂^ϰ(L) = Ψ_ϰ(y_L)` (Lemma 17.5.2 with `b* = ϰ`, and (17.18)).
* `psiK_eq_zero`: the equality case of Theorem 17.7.3.
* `lemma1842`: Lemma 18.4.2, the identity and strict negativity for `L ≠ 0`.

The data are `C²` functions on `ℝ`; only their values on `[0, ϰ]` enter, and every `C²`
function on `[0, ϰ]` extends to one on `ℝ`.
-/

noncomputable section

namespace AngledSofa.Paper.L184

open Real Set MeasureTheory intervalIntegral
open AngledSofa.Obtuse AngledSofa.Obtuse.PartialQ AngledSofa.Obtuse.Concavity

variable {θ ε : ℝ}

/-- The equality case of `psiK_closed_nonpos`: if `Ψ_ϰ(η) = 0` for a Lipschitz `η` vanishing at
both ends of `[0, ϰ]`, then `η = 0` on `[0, ϰ]` (Lemma 17.7.1 applied to the extension by
zero). -/
theorem psiK_closed_eq_zero (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ)
    {η1 η2 : ℝ → ℝ} (l1 : LipI (π - θ - ε) η1) (l2 : LipI (π - θ - ε) η2)
    (a1 : η1 0 = 0) (a2 : η2 0 = 0) (b1 : η1 (π - θ - ε) = 0) (b2 : η2 (π - θ - ε) = 0)
    (hz : PsiK θ ε η1 η2 = 0) : ∀ t ∈ Icc 0 (π - θ - ε), η1 t = 0 ∧ η2 t = 0 := by
  have hpi := pi_pos
  set κ := π - θ - ε with hκ
  have hκ0 : 0 ≤ κ := by linarith
  have hκγ : κ ≤ π - θ := by linarith
  have hγ0 : 0 < π - θ := by linarith
  have hγ1 : π - θ < π / 2 := by linarith
  set e1 : ℝ → ℝ := fun t => η1 (min t κ) with he1
  set e2 : ℝ → ℝ := fun t => η2 (min t κ) with he2
  have m1 : LipI (π - θ) e1 := lipI_extend hκ0 l1
  have m2 : LipI (π - θ) e2 := lipI_extend hκ0 l2
  have c10 : e1 0 = 0 := by simp [he1, min_eq_left hκ0, a1]
  have c20 : e2 0 = 0 := by simp [he2, min_eq_left hκ0, a2]
  have c1γ : e1 (π - θ) = 0 := by simp only [he1]; rw [min_eq_right hκγ, b1]
  have c2γ : e2 (π - θ) = 0 := by simp only [he2]; rw [min_eq_right hκγ, b2]
  have hcc := (closed_curves hγ0 hγ1 m1 m2 c10 c20 c1γ c2γ).2
  have hrw : ∀ t, (deriv e1 t * sin (π - θ - t) + deriv e2 t * cos (π - θ - t)) ^ 2 =
      (deriv e1 t * sin (θ + t) - deriv e2 t * cos (θ + t)) ^ 2 := fun t => by
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub, cos_pi_sub]; ring
  simp only [hrw] at hcc
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM (π - θ) f := fun f hf => BM.of_continuous hf
  have iA : IntervalIntegrable (fun t => e1 t * deriv e2 t - e2 t * deriv e1 t) volume 0 (π - θ) :=
    (((BM.of_lip m1).mul (BM.deriv m2)).sub ((BM.of_lip m2).mul (BM.deriv m1))).ii hγ0.le
  have iB : IntervalIntegrable (fun t => (deriv e1 t * sin (θ + t) - deriv e2 t * cos (θ + t)) ^ 2 +
      (deriv e1 t * sin t - deriv e2 t * cos t) ^ 2) volume 0 (π - θ) :=
    (((((BM.deriv m1).mul (bc _ (by fun_prop))).sub ((BM.deriv m2).mul
      (bc _ (by fun_prop)))).pow 2).add ((((BM.deriv m1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv m2).mul (bc _ (by fun_prop)))).pow 2)).ii hγ0.le
  have eA := integral_extend hκ0 hκγ b1 b2 (fun _ a b da db => a * db - b * da)
    (fun _ => by ring) iA
  have eB := integral_extend hκ0 hκγ b1 b2
    (fun t _ _ da db => (da * sin (θ + t) - db * cos (θ + t)) ^ 2 + (da * sin t - db * cos t) ^ 2)
    (fun _ => by ring) iB
  rw [eA, eB] at hcc
  rw [PsiK, a1, b1, b2] at hz
  have hz' : (3 / 2) * (∫ t in (0 : ℝ)..κ, (η1 t * deriv η2 t - η2 t * deriv η1 t)) -
      (1 / 2) * (∫ t in (0 : ℝ)..κ, ((deriv η1 t * sin (θ + t) - deriv η2 t * cos (θ + t)) ^ 2 +
        (deriv η1 t * sin t - deriv η2 t * cos t) ^ 2)) = 0 := by
    simpa [tipCost] using hz
  intro t ht
  have := hcc hz' t ⟨ht.1, ht.2.trans hκγ⟩
  simp only [he1, he2, min_eq_left ht.2] at this
  exact this

/-- **Theorem 17.7.3, equality case for a partial turn**: for `π/2 < θ < π`, `0 < ε < γ` and
a Lipschitz curve `y ∈ 𝒴_ϰ`, `Ψ_ϰ(y) = 0` forces `y = 0` on `[0, ϰ]`. -/
theorem psiK_eq_zero (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    {y1 y2 : ℝ → ℝ} (l1 : LipI (π - θ - ε) y1) (l2 : LipI (π - θ - ε) y2) (a2 : y2 0 = 0)
    (b2 : sin ε * y1 (π - θ - ε) + cos ε * y2 (π - θ - ε) = 0) (hz : PsiK θ ε y1 y2 = 0) :
    ∀ t ∈ Icc 0 (π - θ - ε), y1 t = 0 ∧ y2 t = 0 := by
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
  have hYv := psiK_YK h0 h1 hε0 hε1 x0 x1
  -- `Ψ(y) = Ψ(η) + Ψ(y_e)`
  have hsum : PsiK θ ε y1 y2 = PsiK θ ε (fun t => y1 t - Y1 t) (fun t => y2 t - Y2 t) +
      PsiK θ ε Y1 Y2 := by
    have A := psiK_eq_integral hκ0 lη1 lη2
    have B := psiK_eq_integral hκ0 lY1 lY2
    have C := psiK_eq_integral hκ0 l1 l2
    rw [z10, z1k, z2k] at A
    rw [Y10, e1, e2] at B
    rw [C, hsplit, A, B]
    have ht : x1 * cos ε * cos ε - -(x1 * sin ε) * sin ε = x1 := by
      linear_combination x1 * py
    rw [ht]
    have ht0 : tipCost θ ε 0 (0 * cos ε - 0 * sin ε) = 0 := by simp [tipCost]
    rw [ht0]
    ring
  rw [hsum] at hz
  have hη0 : PsiK θ ε (fun t => y1 t - Y1 t) (fun t => y2 t - Y2 t) = 0 := by linarith
  have hY0 : PsiK θ ε Y1 Y2 = 0 := by linarith
  -- the endpoint coordinates vanish
  have hs := h.sin_pos
  have a1 := cos_half_pos' h0 hε0 hε1
  have a2' := sin_half_pos h0 hε0 hε1
  have a3 := cos_gbar_pos h0 hε0 hε1
  have a4 := sin_gbar_pos' h0 hε0 hε1
  have a5 := D1K_pos h0 h1 hε0 hε1
  have a6 := D2K_pos h0 h1 hε0 hε1
  have a7 := N1K_pos h0 h1 hε0 hε1
  have a8 := N2K_pos h0 h1 hε0 hε1
  rw [hY0] at hYv
  have k1 : 0 < cos (ε / 2) * N1K θ ε * (D1K θ ε)⁻¹ * (cos (gbarII θ ε))⁻¹ := by positivity
  have k2 : 0 < sin (ε / 2) * N2K θ ε * (D2K θ ε)⁻¹ * (sin (gbarII θ ε))⁻¹ := by positivity
  set k1v := cos (ε / 2) * N1K θ ε * (D1K θ ε)⁻¹ * (cos (gbarII θ ε))⁻¹
  set k2v := sin (ε / 2) * N2K θ ε * (D2K θ ε)⁻¹ * (sin (gbarII θ ε))⁻¹
  have hq : k1v * (x1 - x0) ^ 2 + k2v * (x1 + x0) ^ 2 = 0 := by
    have hs4 : -(sin θ / 4) ≠ 0 := by
      have : 0 < sin θ / 4 := by positivity
      linarith
    exact (mul_eq_zero.1 hYv.symm).resolve_left hs4
  have t1 : 0 ≤ k1v * (x1 - x0) ^ 2 := mul_nonneg k1.le (sq_nonneg _)
  have t2 : 0 ≤ k2v * (x1 + x0) ^ 2 := mul_nonneg k2.le (sq_nonneg _)
  have hm : x1 - x0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (show k1v * (x1 - x0) ^ 2 = 0 by linarith)).resolve_left k1.ne')
  have hp : x1 + x0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (show k2v * (x1 + x0) ^ 2 = 0 by linarith)).resolve_left k2.ne')
  have hx00 : x0 = 0 := by linarith
  have hx10 : x1 = 0 := by linarith
  have hP0 : P = 0 := by rw [hP, PK, hx00, hx10]; ring
  have hP20 : P2 = 0 := by rw [hP2, P2K, hx00, hx10]; ring
  have hYz1 : ∀ t, Y1 t = 0 := fun t => by simp [hY1, YK1, hP0, hP20, hx00, pK2, fK, gK]
  have hYz2 : ∀ t, Y2 t = 0 := fun t => by simp [hY2, YK2, hP0, hP20, pK1, fK, gK]
  have hηz := psiK_closed_eq_zero h0 h1 hε0.le hε1 lη1 lη2 z10 z20 z1k z2k hη0
  intro t ht
  obtain ⟨u1, u2⟩ := hηz t ht
  rw [hYz1] at u1
  rw [hYz2] at u2
  exact ⟨by linarith, by linarith⟩



/-! ## The algebraic identities -/

/-- The pointwise identity behind Lemma 17.5.2: the integrand of `Q₂ − Ψ_ϰ` is
`(½(a a' + b b') − (c/2s)(a² − b²))'`. -/
lemma integrand_alg {a a1 a2 b b1 b2 S C st ct iv : ℝ} (hS : S ^ 2 + C ^ 2 = 1)
    (hθ : st ^ 2 + ct ^ 2 = 1) (hi : st * iv = 1) :
    -C*(b + b2)*(-C*b + S*b1)/2 + S*(b + b2)*(C*b1 + S*b)/2 - iv^2*(C*a - b*(C*ct - S*st))*(C*a + S*a1 - b*(C*ct - S*st) - b1*(C*st + S*ct)) + iv^2*(S*a - b*(C*st + S*ct))*(C*a1 - S*a + b*(C*st + S*ct) - b1*(C*ct - S*st)) - (a + a2)*(C*ct - S*st)*(-a*(C*ct - S*st) + a1*(C*st + S*ct))/2 + (a + a2)*(C*st + S*ct)*(a*(C*st + S*ct) + a1*(C*ct - S*st))/2 + (-C*iv*(C*a + S*a1 - b*(C*ct - S*st) - b1*(C*st + S*ct)) + S*iv*(C*a1 - S*a + b*(C*st + S*ct) - b1*(C*ct - S*st)))^2/2 + (-iv*(C*ct - S*st)*(C*a + S*a1 - b*(C*ct - S*st) - b1*(C*st + S*ct)) + iv*(C*st + S*ct)*(C*a1 - S*a + b*(C*st + S*ct) - b1*(C*ct - S*st)))^2/2 = a*a2/2 + a1^2/2 + b*b2/2 + b1^2/2 - ct*iv*(a*a1 - b*b1) := by
  have hst : st ≠ 0 := by rintro rfl; simp at hi
  rw [← sub_eq_zero, ← mul_right_inj' (pow_ne_zero 2 hst), mul_zero]
  linear_combination ((C^4*a^2*ct^2*iv*st + C^4*a^2*ct^2 + C^4*a^2*iv*st + C^4*a^2 - 2*C^4*a*a1*ct*iv*st^2 - 2*C^4*a*a1*ct*st - 2*C^4*a*b*ct^3*iv*st - 2*C^4*a*b*ct^3 - 2*C^4*a*b*ct*iv*st^3 - 2*C^4*a*b*ct*iv*st - 2*C^4*a*b*ct*st^2 - 2*C^4*a*b*ct - 2*C^4*a*b1*iv*st^2 - 2*C^4*a*b1*st + C^4*a1^2*iv*st^3 + C^4*a1^2*st^2 + 2*C^4*a1*b*ct^2*iv*st^2 + 2*C^4*a1*b*ct^2*st + 2*C^4*a1*b*iv*st^4 + 2*C^4*a1*b*st^3 + C^4*b^2*ct^4*iv*st + C^4*b^2*ct^4 + 2*C^4*b^2*ct^2*iv*st^3 + C^4*b^2*ct^2*iv*st + 2*C^4*b^2*ct^2*st^2 + C^4*b^2*ct^2 + C^4*b^2*iv*st^5 + C^4*b^2*st^4 + 2*C^4*b*b1*ct*iv*st^2 + 2*C^4*b*b1*ct*st + C^4*b1^2*iv*st^3 + C^4*b1^2*st^2 + 2*C^2*S^2*a^2*ct^2*iv*st + 2*C^2*S^2*a^2*ct^2 + 2*C^2*S^2*a^2*iv*st + 2*C^2*S^2*a^2 - 4*C^2*S^2*a*a1*ct*iv*st^2 - 4*C^2*S^2*a*a1*ct*st - 4*C^2*S^2*a*b*ct^3*iv*st - 4*C^2*S^2*a*b*ct^3 - 4*C^2*S^2*a*b*ct*iv*st^3 - 4*C^2*S^2*a*b*ct*iv*st - 4*C^2*S^2*a*b*ct*st^2 - 4*C^2*S^2*a*b*ct - 4*C^2*S^2*a*b1*iv*st^2 - 4*C^2*S^2*a*b1*st + 2*C^2*S^2*a1^2*iv*st^3 + 2*C^2*S^2*a1^2*st^2 + 4*C^2*S^2*a1*b*ct^2*iv*st^2 + 4*C^2*S^2*a1*b*ct^2*st + 4*C^2*S^2*a1*b*iv*st^4 + 4*C^2*S^2*a1*b*st^3 + 2*C^2*S^2*b^2*ct^4*iv*st + 2*C^2*S^2*b^2*ct^4 + 4*C^2*S^2*b^2*ct^2*iv*st^3 + 2*C^2*S^2*b^2*ct^2*iv*st + 4*C^2*S^2*b^2*ct^2*st^2 + 2*C^2*S^2*b^2*ct^2 + 2*C^2*S^2*b^2*iv*st^5 + 2*C^2*S^2*b^2*st^4 + 4*C^2*S^2*b*b1*ct*iv*st^2 + 4*C^2*S^2*b*b1*ct*st + 2*C^2*S^2*b1^2*iv*st^3 + 2*C^2*S^2*b1^2*st^2 - 2*C^2*a^2*iv*st - 2*C^2*a^2 + 4*C^2*a*b*ct*iv*st + 4*C^2*a*b*ct + 2*C^2*a*b1*iv*st^2 + 2*C^2*a*b1*st - 2*C^2*a1*b*iv*st^2 - 2*C^2*a1*b*st - 2*C^2*b^2*ct^2*iv*st - 2*C^2*b^2*ct^2 - 2*C^2*b^2*iv*st^3 - 2*C^2*b^2*st^2 + S^4*a^2*ct^2*iv*st + S^4*a^2*ct^2 + S^4*a^2*iv*st + S^4*a^2 - 2*S^4*a*a1*ct*iv*st^2 - 2*S^4*a*a1*ct*st - 2*S^4*a*b*ct^3*iv*st - 2*S^4*a*b*ct^3 - 2*S^4*a*b*ct*iv*st^3 - 2*S^4*a*b*ct*iv*st - 2*S^4*a*b*ct*st^2 - 2*S^4*a*b*ct - 2*S^4*a*b1*iv*st^2 - 2*S^4*a*b1*st + S^4*a1^2*iv*st^3 + S^4*a1^2*st^2 + 2*S^4*a1*b*ct^2*iv*st^2 + 2*S^4*a1*b*ct^2*st + 2*S^4*a1*b*iv*st^4 + 2*S^4*a1*b*st^3 + S^4*b^2*ct^4*iv*st + S^4*b^2*ct^4 + 2*S^4*b^2*ct^2*iv*st^3 + S^4*b^2*ct^2*iv*st + 2*S^4*b^2*ct^2*st^2 + S^4*b^2*ct^2 + S^4*b^2*iv*st^5 + S^4*b^2*st^4 + 2*S^4*b*b1*ct*iv*st^2 + 2*S^4*b*b1*ct*st + S^4*b1^2*iv*st^3 + S^4*b1^2*st^2 - 2*S^2*a^2*iv*st - 2*S^2*a^2 + 4*S^2*a*b*ct*iv*st + 4*S^2*a*b*ct + 2*S^2*a*b1*iv*st^2 + 2*S^2*a*b1*st - 2*S^2*a1*b*iv*st^2 - 2*S^2*a1*b*st - 2*S^2*b^2*ct^2*iv*st - 2*S^2*b^2*ct^2 - 2*S^2*b^2*iv*st^3 - 2*S^2*b^2*st^2 + 2*a*a1*ct*st - 2*b*b1*ct*st)/2) * hi + ((C^2*a^2*ct^2 + C^2*a^2 - 2*C^2*a*a1*ct*st - 2*C^2*a*b*ct^3 - 2*C^2*a*b*ct*st^2 - 2*C^2*a*b*ct - 2*C^2*a*b1*st + C^2*a1^2*st^2 + 2*C^2*a1*b*ct^2*st + 2*C^2*a1*b*st^3 + C^2*b^2*ct^4 + 2*C^2*b^2*ct^2*st^2 + C^2*b^2*ct^2 + C^2*b^2*st^4 + 2*C^2*b*b1*ct*st + C^2*b1^2*st^2 + S^2*a^2*ct^2 + S^2*a^2 - 2*S^2*a*a1*ct*st - 2*S^2*a*b*ct^3 - 2*S^2*a*b*ct*st^2 - 2*S^2*a*b*ct - 2*S^2*a*b1*st + S^2*a1^2*st^2 + 2*S^2*a1*b*ct^2*st + 2*S^2*a1*b*st^3 + S^2*b^2*ct^4 + 2*S^2*b^2*ct^2*st^2 + S^2*b^2*ct^2 + S^2*b^2*st^4 + 2*S^2*b*b1*ct*st + S^2*b1^2*st^2 + a^2*ct^2*st^2 + a^2*ct^2 + a^2*st^4 - a^2 - 2*a*a1*ct*st + a*a2*ct^2*st^2 + a*a2*st^4 - 2*a*b*ct^3 - 2*a*b*ct*st^2 + 2*a*b*ct + a1^2*st^2 + 2*a1*b*ct^2*st + 2*a1*b*st^3 - 2*a1*b*st + b^2*ct^4 + 2*b^2*ct^2*st^2 - b^2*ct^2 + b^2*st^4 - b^2*st^2 + 2*b*b1*ct*st + b*b2*st^2 + b1^2*st^2)/2) * hS + ((a^2*st^2 + a^2 + a*a2*st^2 - 2*a*b*ct + 2*a1*b*st + b^2*ct^2 + b^2*st^2)/2) * hθ

/-- The endpoint identity: `(½(a a' + b b') − (c/2s)(a² − b²))` at the ends, the tip term and
`𝒯(x₀, x₁)` cancel ((17.18)). -/
lemma bdry_alg {a0 a10 bk b1k st ct sh ch iv idet icg isg : ℝ}
    (hθ : st ^ 2 + ct ^ 2 = 1) (hh : sh ^ 2 + ch ^ 2 = 1) (hi : st * iv = 1)
    (hd : (ct*(2*ch*ct*sh + st*(ch^2 - sh^2)) - st*(2*ch*sh*st - ct*(ch^2 - sh^2))) * idet = 1) (hcg : (-ch*ct + sh*st) * icg = 1) (hsg : (ch*st + ct*sh) * isg = 1) :
    a0^2*ct*iv/2 - a0*a10/2 + b1k*bk/2 + bk^2*ct*iv/2 + idet*(-a0*ct + a10*st)*(-a0*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*ct)/2 - idet*(a0*st + a10*ct)*(-a0*(2*ch*ct*sh + st*(ch^2 - sh^2)) + bk*st)/2 + idet*(-a0*(2*ch*ct*sh + st*(ch^2 - sh^2)) + bk*st)*(b1k*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*(2*ch*ct*sh + st*(ch^2 - sh^2)))/2 - idet*(-a0*(2*ch*sh*st - ct*(ch^2 - sh^2)) + bk*ct)*(b1k*(2*ch*ct*sh + st*(ch^2 - sh^2)) - bk*(2*ch*sh*st - ct*(ch^2 - sh^2)))/2 + st*(ch*icg*(-a0*iv + 4*bk*ch^2*iv*sh^2 + bk*iv*(ch^2 - sh^2)^2)^2 - isg*sh*(a0*iv + 4*bk*ch^2*iv*sh^2 + bk*iv*(ch^2 - sh^2)^2)^2)/4 = 0 := by
  have hst : st ≠ 0 := by rintro rfl; simp at hi
  have hd0 : (ct*(2*ch*ct*sh + st*(ch^2 - sh^2)) - st*(2*ch*sh*st - ct*(ch^2 - sh^2))) ≠ 0 := by intro h; rw [h, zero_mul] at hd; exact zero_ne_one hd
  have hcg0 : (-ch*ct + sh*st) ≠ 0 := by intro h; rw [h, zero_mul] at hcg; exact zero_ne_one hcg
  have hsg0 : (ch*st + ct*sh) ≠ 0 := by intro h; rw [h, zero_mul] at hsg; exact zero_ne_one hsg
  have hM : st ^ 2 * (ct*(2*ch*ct*sh + st*(ch^2 - sh^2)) - st*(2*ch*sh*st - ct*(ch^2 - sh^2))) * (-ch*ct + sh*st) * (ch*st + ct*sh) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hst) hd0) hcg0) hsg0
  rw [← mul_right_inj' hM, mul_zero]
  linear_combination (-st*(ch*ct - sh*st)^2*(ch*st + ct*sh)^2*(a0^2*ch*icg*iv*st + a0^2*ch*icg + 2*a0^2*ct - a0^2*isg*iv*sh*st - a0^2*isg*sh - 2*a0*bk*ch^5*icg*iv*st - 2*a0*bk*ch^5*icg - 2*a0*bk*ch^4*isg*iv*sh*st - 2*a0*bk*ch^4*isg*sh - 4*a0*bk*ch^3*icg*iv*sh^2*st - 4*a0*bk*ch^3*icg*sh^2 - 4*a0*bk*ch^2*isg*iv*sh^3*st - 4*a0*bk*ch^2*isg*sh^3 - 2*a0*bk*ch*icg*iv*sh^4*st - 2*a0*bk*ch*icg*sh^4 - 2*a0*bk*isg*iv*sh^5*st - 2*a0*bk*isg*sh^5 + bk^2*ch^9*icg*iv*st + bk^2*ch^9*icg - bk^2*ch^8*isg*iv*sh*st - bk^2*ch^8*isg*sh + 4*bk^2*ch^7*icg*iv*sh^2*st + 4*bk^2*ch^7*icg*sh^2 - 4*bk^2*ch^6*isg*iv*sh^3*st - 4*bk^2*ch^6*isg*sh^3 + 6*bk^2*ch^5*icg*iv*sh^4*st + 6*bk^2*ch^5*icg*sh^4 - 6*bk^2*ch^4*isg*iv*sh^5*st - 6*bk^2*ch^4*isg*sh^5 + 4*bk^2*ch^3*icg*iv*sh^6*st + 4*bk^2*ch^3*icg*sh^6 - 4*bk^2*ch^2*isg*iv*sh^7*st - 4*bk^2*ch^2*isg*sh^7 + bk^2*ch*icg*iv*sh^8*st + bk^2*ch*icg*sh^8 + 2*bk^2*ct - bk^2*isg*iv*sh^9*st - bk^2*isg*sh^9)/2) * hi + (st^2*(ch*ct - sh*st)*(ch*st + ct*sh)*(a0^2*ch^2*ct^2 - a0^2*ch^2*st^2 - 4*a0^2*ch*ct*sh*st - a0^2*ct^2*sh^2 + a0^2*sh^2*st^2 - 2*a0*a10*ch^2*ct*st - 2*a0*a10*ch*ct^2*sh + 2*a0*a10*ch*sh*st^2 + 2*a0*a10*ct*sh^2*st + a0*bk*ch^4*ct^2 + a0*bk*ch^4*st^2 + 2*a0*bk*ch^2*ct^2*sh^2 + 2*a0*bk*ch^2*sh^2*st^2 + a0*bk*ct^2*sh^4 + a0*bk*ct^2 + a0*bk*sh^4*st^2 + a0*bk*st^2 + 2*b1k*bk*ch^2*ct*st + 2*b1k*bk*ch*ct^2*sh - 2*b1k*bk*ch*sh*st^2 - 2*b1k*bk*ct*sh^2*st + bk^2*ch^2*ct^2 - bk^2*ch^2*st^2 - 4*bk^2*ch*ct*sh*st - bk^2*ct^2*sh^2 + bk^2*sh^2*st^2)/2) * hd + (ch*st*(ch*ct - sh*st)*(ch*st + ct*sh)^2*(a0 - bk*ch^4 - 2*bk*ch^2*sh^2 - bk*sh^4)^2/2) * hcg + (sh*st*(ch*ct - sh*st)^2*(ch*st + ct*sh)*(a0 + bk*ch^4 + 2*bk*ch^2*sh^2 + bk*sh^4)^2/2) * hsg + (-(a0^2*ch^4*ct*st^3 + 3*a0^2*ch^3*ct^2*sh*st^2 - a0^2*ch^3*sh*st^4 + 2*a0^2*ch^2*ct^3*sh^2*st - 4*a0^2*ch^2*ct*sh^2*st^3 - 3*a0^2*ch*ct^2*sh^3*st^2 + a0^2*ch*sh^3*st^4 + a0^2*ct*sh^4*st^3 + 2*a0*bk*ch^8*ct*st + 4*a0*bk*ch^7*ct^2*sh - 2*a0*bk*ch^7*sh*st^2 - 2*a0*bk*ch^7*sh + 4*a0*bk*ch^6*ct*sh^2*st - a0*bk*ch^6*ct*st^3 - a0*bk*ch^6*ct*st + 12*a0*bk*ch^5*ct^2*sh^3 - a0*bk*ch^5*ct^2*sh*st^2 - 2*a0*bk*ch^5*ct^2*sh - 6*a0*bk*ch^5*sh^3*st^2 - 6*a0*bk*ch^5*sh^3 + a0*bk*ch^5*sh*st^4 + a0*bk*ch^5*sh*st^2 + a0*bk*ch^5*sh - a0*bk*ch^4*ct*sh^2*st^3 - a0*bk*ch^4*ct*sh^2*st + 12*a0*bk*ch^3*ct^2*sh^5 - 2*a0*bk*ch^3*ct^2*sh^3*st^2 - 4*a0*bk*ch^3*ct^2*sh^3 - 6*a0*bk*ch^3*sh^5*st^2 - 6*a0*bk*ch^3*sh^5 + 2*a0*bk*ch^3*sh^3*st^4 + 2*a0*bk*ch^3*sh^3*st^2 + 2*a0*bk*ch^3*sh^3 - 4*a0*bk*ch^2*ct*sh^6*st + a0*bk*ch^2*ct*sh^4*st^3 + a0*bk*ch^2*ct*sh^4*st - a0*bk*ch^2*ct*st^3 - a0*bk*ch^2*ct*st + 4*a0*bk*ch*ct^2*sh^7 - a0*bk*ch*ct^2*sh^5*st^2 - 2*a0*bk*ch*ct^2*sh^5 - a0*bk*ch*ct^2*sh*st^2 - 2*a0*bk*ch*ct^2*sh - 2*a0*bk*ch*sh^7*st^2 - 2*a0*bk*ch*sh^7 + a0*bk*ch*sh^5*st^4 + a0*bk*ch*sh^5*st^2 + a0*bk*ch*sh^5 + a0*bk*ch*sh*st^4 + a0*bk*ch*sh*st^2 + a0*bk*ch*sh - 2*a0*bk*ct*sh^8*st + a0*bk*ct*sh^6*st^3 + a0*bk*ct*sh^6*st + a0*bk*ct*sh^2*st^3 + a0*bk*ct*sh^2*st - bk^2*ch^12*ct*st - 4*bk^2*ch^11*ct^2*sh + bk^2*ch^11*sh*st^2 + bk^2*ch^11*sh - 12*bk^2*ch^9*ct^2*sh^3 + 3*bk^2*ch^9*sh^3*st^2 + 3*bk^2*ch^9*sh^3 + 9*bk^2*ch^8*ct*sh^4*st - 8*bk^2*ch^7*ct^2*sh^5 + 2*bk^2*ch^7*sh^5*st^2 + 2*bk^2*ch^7*sh^5 + 16*bk^2*ch^6*ct*sh^6*st + 8*bk^2*ch^5*ct^2*sh^7 - 2*bk^2*ch^5*sh^7*st^2 - 2*bk^2*ch^5*sh^7 + 9*bk^2*ch^4*ct*sh^8*st + bk^2*ch^4*ct*st^3 + bk^2*ch^4*ct*st + 12*bk^2*ch^3*ct^2*sh^9 + 3*bk^2*ch^3*ct^2*sh*st^2 + 4*bk^2*ch^3*ct^2*sh - 3*bk^2*ch^3*sh^9*st^2 - 3*bk^2*ch^3*sh^9 - bk^2*ch^3*sh*st^4 - bk^2*ch^3*sh*st^2 - bk^2*ch^3*sh + 2*bk^2*ch^2*ct^3*sh^2*st - 4*bk^2*ch^2*ct*sh^2*st^3 - 4*bk^2*ch^2*ct*sh^2*st + 4*bk^2*ch*ct^2*sh^11 - 3*bk^2*ch*ct^2*sh^3*st^2 - 4*bk^2*ch*ct^2*sh^3 - bk^2*ch*sh^11*st^2 - bk^2*ch*sh^11 + bk^2*ch*sh^3*st^4 + bk^2*ch*sh^3*st^2 + bk^2*ch*sh^3 - bk^2*ct*sh^12*st + bk^2*ct*sh^4*st^3 + bk^2*ct*sh^4*st)/2) * hθ + (bk*(2*a0*ch^6*ct^3*st - 2*a0*ch^6*ct*st + 4*a0*ch^5*ct^4*sh - 6*a0*ch^5*ct^2*sh + 2*a0*ch^5*sh + 2*a0*ch^4*ct^3*sh^2*st + a0*ch^4*ct^3*st - 2*a0*ch^4*ct*sh^2*st - a0*ch^4*ct*st + 8*a0*ch^3*ct^4*sh^3 + 2*a0*ch^3*ct^4*sh - 12*a0*ch^3*ct^2*sh^3 - 3*a0*ch^3*ct^2*sh + 4*a0*ch^3*sh^3 + a0*ch^3*sh - 2*a0*ch^2*ct^3*sh^4*st + a0*ch^2*ct^3*st + 2*a0*ch^2*ct*sh^4*st - a0*ch^2*ct*st + 4*a0*ch*ct^4*sh^5 + 2*a0*ch*ct^4*sh^3 + 2*a0*ch*ct^4*sh - 6*a0*ch*ct^2*sh^5 - 3*a0*ch*ct^2*sh^3 - 3*a0*ch*ct^2*sh + 2*a0*ch*sh^5 + a0*ch*sh^3 + a0*ch*sh - 2*a0*ct^3*sh^6*st - a0*ct^3*sh^4*st - a0*ct^3*sh^2*st + 2*a0*ct*sh^6*st + a0*ct*sh^4*st + a0*ct*sh^2*st - bk*ch^10*ct^3*st + bk*ch^10*ct*st - 4*bk*ch^9*ct^4*sh + 5*bk*ch^9*ct^2*sh - bk*ch^9*sh + 3*bk*ch^8*ct^3*sh^2*st - bk*ch^8*ct^3*st - bk*ch^8*ct*sh^2*st + bk*ch^8*ct*st - 8*bk*ch^7*ct^4*sh^3 - 4*bk*ch^7*ct^4*sh + 10*bk*ch^7*ct^2*sh^3 + 5*bk*ch^7*ct^2*sh - 2*bk*ch^7*sh^3 - bk*ch^7*sh + 14*bk*ch^6*ct^3*sh^4*st + 4*bk*ch^6*ct^3*sh^2*st - bk*ch^6*ct^3*st - 8*bk*ch^6*ct*sh^4*st - 2*bk*ch^6*ct*sh^2*st + bk*ch^6*ct*st - 4*bk*ch^5*ct^4*sh^3 - 4*bk*ch^5*ct^4*sh + 5*bk*ch^5*ct^2*sh^3 + 5*bk*ch^5*ct^2*sh - bk*ch^5*sh^3 - bk*ch^5*sh + 14*bk*ch^4*ct^3*sh^6*st + 10*bk*ch^4*ct^3*sh^4*st + 5*bk*ch^4*ct^3*sh^2*st - bk*ch^4*ct^3*st - 8*bk*ch^4*ct*sh^6*st - 6*bk*ch^4*ct*sh^4*st - 3*bk*ch^4*ct*sh^2*st + bk*ch^4*ct*st + 8*bk*ch^3*ct^4*sh^7 + 4*bk*ch^3*ct^4*sh^5 - 4*bk*ch^3*ct^4*sh - 10*bk*ch^3*ct^2*sh^7 - 5*bk*ch^3*ct^2*sh^5 + 5*bk*ch^3*ct^2*sh + 2*bk*ch^3*sh^7 + bk*ch^3*sh^5 - bk*ch^3*sh + 3*bk*ch^2*ct^3*sh^8*st + 4*bk*ch^2*ct^3*sh^6*st + 5*bk*ch^2*ct^3*sh^4*st + 6*bk*ch^2*ct^3*sh^2*st - bk*ch^2*ct*sh^8*st - 2*bk*ch^2*ct*sh^6*st - 3*bk*ch^2*ct*sh^4*st - 4*bk*ch^2*ct*sh^2*st + 4*bk*ch*ct^4*sh^9 + 4*bk*ch*ct^4*sh^7 + 4*bk*ch*ct^4*sh^5 + 4*bk*ch*ct^4*sh^3 - 5*bk*ch*ct^2*sh^9 - 5*bk*ch*ct^2*sh^7 - 5*bk*ch*ct^2*sh^5 - 5*bk*ch*ct^2*sh^3 + bk*ch*sh^9 + bk*ch*sh^7 + bk*ch*sh^5 + bk*ch*sh^3 - bk*ct^3*sh^10*st - bk*ct^3*sh^8*st - bk*ct^3*sh^6*st - bk*ct^3*sh^4*st + bk*ct*sh^10*st + bk*ct*sh^8*st + bk*ct*sh^6*st + bk*ct*sh^4*st)/2) * hh

/-! ## The closed curve `Γ_L` of the homogeneous data -/

/-- The signed area functional `J(p) = ½ ∫_0^L p × p'` of an arc `p = (p₁, p₂)` on `[0, L]`. -/
def curveJ (L : ℝ) (p1 p2 : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ t in (0 : ℝ)..L, (p1 t * deriv p2 t - p2 t * deriv p1 t)

/-- The signed area `J = ½ x × y` of the segment from `x` to `y`. -/
def segJ (x1 x2 y1 y2 : ℝ) : ℝ := (1 / 2) * (x1 * y2 - x2 * y1)

/-- First coordinate of the corner `y_L = (a v₂ − b v₁)/s` of the data `L = (a, b)`. -/
def yL1 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := (a t * cos t - b t * cos (θ + t)) / sin θ

/-- Second coordinate of the corner `y_L = (a v₂ − b v₁)/s`. -/
def yL2 (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ := (a t * sin t - b t * sin (θ + t)) / sin θ

/-- First coordinate of the arc `A = a e₁ + a' v₁` (envelope of the first wall). -/
def arcA1 (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := a t * sin (θ + t) + deriv a t * cos (θ + t)

/-- Second coordinate of the arc `A = a e₁ + a' v₁`. -/
def arcA2 (θ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := -(a t * cos (θ + t)) + deriv a t * sin (θ + t)

/-- First coordinate of the arc `C = b e₂ + b' v₂` (envelope of the second wall). -/
def arcC1 (b : ℝ → ℝ) (t : ℝ) : ℝ := b t * sin t + deriv b t * cos t

/-- Second coordinate of the arc `C = b e₂ + b' v₂`. -/
def arcC2 (b : ℝ → ℝ) (t : ℝ) : ℝ := -(b t * cos t) + deriv b t * sin t

/-- The determinant of the lines `e₁(0) · z = a(0)` and `e₂(ϰ) · z = b(ϰ)`. -/
def tipDet (θ ε : ℝ) : ℝ := sin (π - θ - ε) * cos θ - sin θ * cos (π - θ - ε)

/-- First coordinate of the tip `V`, the intersection of `e₁(0) · z = a(0)` and
`e₂(ϰ) · z = b(ϰ)`. -/
def tipV1 (θ ε : ℝ) (a b : ℝ → ℝ) : ℝ :=
  (cos θ * b (π - θ - ε) - cos (π - θ - ε) * a 0) / tipDet θ ε

/-- Second coordinate of the tip `V`. -/
def tipV2 (θ ε : ℝ) (a b : ℝ → ℝ) : ℝ :=
  (sin θ * b (π - θ - ε) - sin (π - θ - ε) * a 0) / tipDet θ ε

/-- **The homogeneous quadratic part `Q₂^ϰ(L)`** of `Q_ϰ` (Section 18.4): the signed area
`J(Γ_L)` of the closed curve `Γ_L` built from the data `L = (a, b)` with the fixed vertices
`P^±` replaced by `0`,
`y_L → 0 → C(0) → C → V → A(0) → A → 0 → y_L(0)`,
each arc traversed from `t = 0` to `t = ϰ = π − θ − ε`. -/
def Q2K (θ ε : ℝ) (a b : ℝ → ℝ) : ℝ :=
  curveJ (π - θ - ε) (yL1 θ a b) (yL2 θ a b) +
    segJ (yL1 θ a b (π - θ - ε)) (yL2 θ a b (π - θ - ε)) 0 0 +
    segJ 0 0 (arcC1 b 0) (arcC2 b 0) + curveJ (π - θ - ε) (arcC1 b) (arcC2 b) +
    segJ (arcC1 b (π - θ - ε)) (arcC2 b (π - θ - ε)) (tipV1 θ ε a b) (tipV2 θ ε a b) +
    segJ (tipV1 θ ε a b) (tipV2 θ ε a b) (arcA1 θ a 0) (arcA2 θ a 0) +
    curveJ (π - θ - ε) (arcA1 θ a) (arcA2 θ a) +
    segJ (arcA1 θ a (π - θ - ε)) (arcA2 θ a (π - θ - ε)) 0 0 +
    segJ 0 0 (yL1 θ a b 0) (yL2 θ a b 0)

/-- The potential `Φ = ½(a a' + b b') − (c/2s)(a² − b²)` of the integrand of `Q₂ − Ψ_ϰ`. -/
def phiK (θ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * (a t * deriv a t + b t * deriv b t) -
    cos θ / (2 * sin θ) * (a t * a t - b t * b t)

/-! ## Derivatives for `C²` data -/

section Deriv

variable {a b : ℝ → ℝ}

lemma c2_facts (ha : ContDiff ℝ 2 a) :
    (∀ t, HasDerivAt a (deriv a t) t) ∧ (∀ t, HasDerivAt (deriv a) (deriv (deriv a) t) t) ∧
      Continuous a ∧ Continuous (deriv a) ∧ Continuous (deriv (deriv a)) := by
  have h1 : ContDiff ℝ 1 (deriv a) := by simpa using ha.iterate_deriv' 1 1
  have h0 : ContDiff ℝ 0 (deriv (deriv a)) := by simpa using ha.iterate_deriv' 0 2
  have da := ha.differentiable two_ne_zero
  have dda := h1.differentiable one_ne_zero
  exact ⟨fun t => (da t).hasDerivAt, fun t => (dda t).hasDerivAt, ha.continuous, h1.continuous,
    h0.continuous⟩

lemma deriv_yL1 (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    deriv (yL1 θ a b) = fun t => (deriv a t * cos t - a t * sin t - deriv b t * cos (θ + t) +
      b t * sin (θ + t)) / sin θ := by
  obtain ⟨ha1, -, -⟩ := c2_facts ha
  obtain ⟨hb1, -, -⟩ := c2_facts hb
  funext t
  have h : HasDerivAt (yL1 θ a b) _ t :=
    (((ha1 t).mul (hasDerivAt_cos t)).sub ((hb1 t).mul
      (((hasDerivAt_id' t).const_add θ).cos))).div_const (sin θ)
  rw [h.deriv]; ring

lemma deriv_yL2 (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    deriv (yL2 θ a b) = fun t => (deriv a t * sin t + a t * cos t - deriv b t * sin (θ + t) -
      b t * cos (θ + t)) / sin θ := by
  obtain ⟨ha1, -, -⟩ := c2_facts ha
  obtain ⟨hb1, -, -⟩ := c2_facts hb
  funext t
  have h : HasDerivAt (yL2 θ a b) _ t :=
    (((ha1 t).mul (hasDerivAt_sin t)).sub ((hb1 t).mul
      (((hasDerivAt_id' t).const_add θ).sin))).div_const (sin θ)
  rw [h.deriv]; ring

lemma deriv_arcA1 (ha : ContDiff ℝ 2 a) :
    deriv (arcA1 θ a) = fun t => (a t + deriv (deriv a) t) * cos (θ + t) := by
  obtain ⟨ha1, ha2, -⟩ := c2_facts ha
  funext t
  have h : HasDerivAt (arcA1 θ a) _ t :=
    ((ha1 t).mul (((hasDerivAt_id' t).const_add θ).sin)).add
      ((ha2 t).mul (((hasDerivAt_id' t).const_add θ).cos))
  rw [h.deriv]; ring

lemma deriv_arcA2 (ha : ContDiff ℝ 2 a) :
    deriv (arcA2 θ a) = fun t => (a t + deriv (deriv a) t) * sin (θ + t) := by
  obtain ⟨ha1, ha2, -⟩ := c2_facts ha
  funext t
  have h : HasDerivAt (arcA2 θ a) _ t :=
    ((ha1 t).mul (((hasDerivAt_id' t).const_add θ).cos)).neg.add
      ((ha2 t).mul (((hasDerivAt_id' t).const_add θ).sin))
  rw [h.deriv]; ring

lemma deriv_arcC1 (hb : ContDiff ℝ 2 b) :
    deriv (arcC1 b) = fun t => (b t + deriv (deriv b) t) * cos t := by
  obtain ⟨hb1, hb2, -⟩ := c2_facts hb
  funext t
  have h : HasDerivAt (arcC1 b) _ t :=
    ((hb1 t).mul (hasDerivAt_sin t)).add ((hb2 t).mul (hasDerivAt_cos t))
  rw [h.deriv]; ring

lemma deriv_arcC2 (hb : ContDiff ℝ 2 b) :
    deriv (arcC2 b) = fun t => (b t + deriv (deriv b) t) * sin t := by
  obtain ⟨hb1, hb2, -⟩ := c2_facts hb
  funext t
  have h : HasDerivAt (arcC2 b) _ t :=
    ((hb1 t).mul (hasDerivAt_cos t)).neg.add ((hb2 t).mul (hasDerivAt_sin t))
  rw [h.deriv]; ring

/-- Lemma 17.5.2 with `b* = ϰ`, pointwise: the integrand of `Q₂ − Ψ_ϰ` is `Φ'`. -/
lemma hasDerivAt_phiK (hs : sin θ ≠ 0) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (t : ℝ) :
    HasDerivAt (phiK θ a b)
      (1 / 2 * (arcC1 b t * deriv (arcC2 b) t - arcC2 b t * deriv (arcC1 b) t) +
        1 / 2 * (arcA1 θ a t * deriv (arcA2 θ a) t - arcA2 θ a t * deriv (arcA1 θ a) t) -
        (yL1 θ a b t * deriv (yL2 θ a b) t - yL2 θ a b t * deriv (yL1 θ a b) t) +
        1 / 2 * ((deriv (yL1 θ a b) t * sin (θ + t) - deriv (yL2 θ a b) t * cos (θ + t)) ^ 2 +
          (deriv (yL1 θ a b) t * sin t - deriv (yL2 θ a b) t * cos t) ^ 2)) t := by
  obtain ⟨ha1, ha2, -⟩ := c2_facts ha
  obtain ⟨hb1, hb2, -⟩ := c2_facts hb
  have h : HasDerivAt (phiK θ a b) _ t :=
    ((((ha1 t).mul (ha2 t)).add ((hb1 t).mul (hb2 t))).const_mul (1 / 2)).sub
      ((((ha1 t).mul (ha1 t)).sub ((hb1 t).mul (hb1 t))).const_mul (cos θ / (2 * sin θ)))
  refine h.congr_deriv ?_
  rw [deriv_yL1 ha hb, deriv_yL2 ha hb, deriv_arcA1 ha, deriv_arcA2 ha, deriv_arcC1 hb,
    deriv_arcC2 hb]
  simp only [yL1, yL2, arcA1, arcA2, arcC1, arcC2, sin_add, cos_add, div_eq_mul_inv]
  have hi : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  linear_combination -(integrand_alg (a := a t) (a1 := deriv a t) (a2 := deriv (deriv a) t)
    (b := b t) (b1 := deriv b t) (b2 := deriv (deriv b) t) (sin_sq_add_cos_sq t)
    (sin_sq_add_cos_sq θ) hi)

end Deriv

/-! ## The endpoint terms -/

lemma tipDet_neg (h0 : π / 2 < θ) (hε0 : 0 < ε) (hε1 : ε < π - θ) :
    tipDet θ ε < 0 := by
  have : tipDet θ ε = sin (π - θ - ε - θ) := by
    have := sin_sub (π - θ - ε) θ; rw [tipDet]; linarith
  rw [this]
  have hpi := pi_pos
  have : sin (-(π - θ - ε - θ)) > 0 := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_neg] at this
  linarith

/-- The endpoint identity (17.18) together with the boundary values of `Φ`: for data with
`b(0) = a(ϰ) = 0`, `Φ(ϰ) − Φ(0) + ½ (C(ϰ) × V + V × A(0)) + 𝒯(x₀, x₁) = 0`. -/
lemma bdry_eval (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    {a b : ℝ → ℝ} (haκ : a (π - θ - ε) = 0) (hb0 : b 0 = 0) :
    phiK θ a b (π - θ - ε) - phiK θ a b 0 +
      segJ (arcC1 b (π - θ - ε)) (arcC2 b (π - θ - ε)) (tipV1 θ ε a b) (tipV2 θ ε a b) +
      segJ (tipV1 θ ε a b) (tipV2 θ ε a b) (arcA1 θ a 0) (arcA2 θ a 0) +
      tipCost θ ε (yL1 θ a b 0)
        (yL1 θ a b (π - θ - ε) * cos ε - yL2 θ a b (π - θ - ε) * sin ε) = 0 := by
  have hs : sin θ ≠ 0 := (Teardrop.Angle.sin_pos ⟨h0.le, h1⟩).ne'
  have hD := (tipDet_neg h0 hε0 hε1).ne
  have hcg := (cos_gbar_pos h0 hε0 hε1).ne'
  have hsg := (sin_gbar_pos' h0 hε0 hε1).ne'
  have hsk : sin (π - θ - ε) = sin θ * cos ε + cos θ * sin ε := by
    rw [show π - θ - ε = π - (θ + ε) by ring, sin_pi_sub, sin_add]
  have hck : cos (π - θ - ε) = -(cos θ * cos ε - sin θ * sin ε) := by
    rw [show π - θ - ε = π - (θ + ε) by ring, cos_pi_sub, cos_add]
  have hck' : cos (θ + (π - θ - ε)) = -cos ε := by
    rw [show θ + (π - θ - ε) = π - ε by ring, cos_pi_sub]
  have hsk' : sin (θ + (π - θ - ε)) = sin ε := by
    rw [show θ + (π - θ - ε) = π - ε by ring, sin_pi_sub]
  have hce : cos ε = cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2 := by
    have := cos_add (ε / 2) (ε / 2); rw [add_halves] at this; linear_combination this
  have hse : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    have := sin_add (ε / 2) (ε / 2); rw [add_halves] at this; linear_combination this
  have hcgv : cos (gbarII θ ε) = -(cos θ * cos (ε / 2) - sin θ * sin (ε / 2)) := by
    rw [gbarII, show π - θ - ε / 2 = π - (θ + ε / 2) by ring, cos_pi_sub, cos_add]
  have hsgv : sin (gbarII θ ε) = sin θ * cos (ε / 2) + cos θ * sin (ε / 2) := by
    rw [gbarII, show π - θ - ε / 2 = π - (θ + ε / 2) by ring, sin_pi_sub, sin_add]
  have hDv : tipDet θ ε = (sin θ * cos ε + cos θ * sin ε) * cos θ -
      sin θ * -(cos θ * cos ε - sin θ * sin ε) := by rw [tipDet, hsk, hck]
  rw [hce, hse] at hDv
  have hi : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have key := bdry_alg (a0 := a 0) (a10 := deriv a 0) (bk := b (π - θ - ε))
    (b1k := deriv b (π - θ - ε)) (st := sin θ) (ct := cos θ) (sh := sin (ε / 2))
    (ch := cos (ε / 2)) (iv := (sin θ)⁻¹) (idet := (tipDet θ ε)⁻¹)
    (icg := (cos (gbarII θ ε))⁻¹) (isg := (sin (gbarII θ ε))⁻¹)
    (sin_sq_add_cos_sq θ) (sin_sq_add_cos_sq (ε / 2)) hi
    (by rw [← mul_inv_cancel₀ hD]; congr 1; rw [hDv]; ring)
    (by rw [← mul_inv_cancel₀ hcg]; congr 1; rw [hcgv]; ring)
    (by rw [← mul_inv_cancel₀ hsg]; congr 1; rw [hsgv]; ring)
  simp only [phiK, segJ, tipV1, tipV2, arcA1, arcA2, arcC1, arcC2, yL1, yL2, tipCost, haκ, hb0,
    hsk, hck, hck', hsk', add_zero, cos_zero]
  rw [hce, hse]
  linear_combination key

/-! ## Lemma 18.4.2 -/

lemma lin4 {L : ℝ} {X Y Z W : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hZ : Continuous Z) (hW : Continuous W) :
    ∫ t in (0 : ℝ)..L, (1 / 2 * X t + 1 / 2 * Y t - Z t + 1 / 2 * W t) =
      1 / 2 * (∫ t in (0 : ℝ)..L, X t) + 1 / 2 * (∫ t in (0 : ℝ)..L, Y t) -
        (∫ t in (0 : ℝ)..L, Z t) + 1 / 2 * (∫ t in (0 : ℝ)..L, W t) := by
  have i : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 L :=
    fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  all_goals exact i _ (by fun_prop)

/-- **Lemma 18.4.2, the identity** `Q₂^ϰ(L) = Ψ_ϰ(y_L)` for homogeneous data `L = (a, b)`
with `b(0) = a(ϰ) = 0`. The data are taken `C²` on `ℝ` (every `C²` function on `[0, ϰ]`
extends to one), and only their values on `[0, ϰ]` enter. -/
theorem q2K_eq_psiK (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (haκ : a (π - θ - ε) = 0)
    (hb0 : b 0 = 0) : Q2K θ ε a b = PsiK θ ε (yL1 θ a b) (yL2 θ a b) := by
  have hs : sin θ ≠ 0 := (Teardrop.Angle.sin_pos ⟨h0.le, h1⟩).ne'
  obtain ⟨-, -, ca, ca1, ca2⟩ := c2_facts ha
  obtain ⟨-, -, cb, cb1, cb2⟩ := c2_facts hb
  have cy1 : Continuous (yL1 θ a b) := by unfold yL1; fun_prop
  have cy2 : Continuous (yL2 θ a b) := by unfold yL2; fun_prop
  have cA1 : Continuous (arcA1 θ a) := by unfold arcA1; fun_prop
  have cA2 : Continuous (arcA2 θ a) := by unfold arcA2; fun_prop
  have cC1 : Continuous (arcC1 b) := by unfold arcC1; fun_prop
  have cC2 : Continuous (arcC2 b) := by unfold arcC2; fun_prop
  have dy1 : Continuous (deriv (yL1 θ a b)) := by rw [deriv_yL1 ha hb]; fun_prop
  have dy2 : Continuous (deriv (yL2 θ a b)) := by rw [deriv_yL2 ha hb]; fun_prop
  have dA1 : Continuous (deriv (arcA1 θ a)) := by rw [deriv_arcA1 ha]; fun_prop
  have dA2 : Continuous (deriv (arcA2 θ a)) := by rw [deriv_arcA2 ha]; fun_prop
  have dC1 : Continuous (deriv (arcC1 b)) := by rw [deriv_arcC1 hb]; fun_prop
  have dC2 : Continuous (deriv (arcC2 b)) := by rw [deriv_arcC2 hb]; fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π - θ - ε)
    (fun t _ => hasDerivAt_phiK hs ha hb t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have lin := lin4 (L := π - θ - ε)
    (X := fun t => arcC1 b t * deriv (arcC2 b) t - arcC2 b t * deriv (arcC1 b) t)
    (Y := fun t => arcA1 θ a t * deriv (arcA2 θ a) t - arcA2 θ a t * deriv (arcA1 θ a) t)
    (Z := fun t => yL1 θ a b t * deriv (yL2 θ a b) t - yL2 θ a b t * deriv (yL1 θ a b) t)
    (W := fun t => (deriv (yL1 θ a b) t * sin (θ + t) - deriv (yL2 θ a b) t * cos (θ + t)) ^ 2 +
      (deriv (yL1 θ a b) t * sin t - deriv (yL2 θ a b) t * cos t) ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  beta_reduce at lin
  rw [lin] at hF
  have hB := bdry_eval h0 h1 hε0 hε1 haκ hb0
  have z1 : ∀ x y : ℝ, segJ x y 0 0 = 0 := fun x y => by simp [segJ]
  have z2 : ∀ x y : ℝ, segJ 0 0 x y = 0 := fun x y => by simp [segJ]
  rw [Q2K, PsiK, curveJ, curveJ, curveJ, z1, z1, z2, z2]
  linarith

/-- **Lemma 18.4.2** (strict concavity for a partial turn). Let `π/2 < θ < π`, `0 < ε < γ`,
`ϰ = γ − ε`, and let `L = (a, b)` be homogeneous data (`C²`, with `a(ϰ) = b(0) = 0`). Then the
homogeneous quadratic part satisfies `Q₂^ϰ(L) = Ψ_ϰ(y_L)`, and it is strictly negative unless
`L = 0` on `[0, ϰ]`. The data are taken `C²` on `ℝ` (every `C²` function on `[0, ϰ]` extends to
one); only their values on `[0, ϰ]` enter. -/
theorem lemma1842 (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 < ε) (hε1 : ε < π - θ)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (haκ : a (π - θ - ε) = 0)
    (hb0 : b 0 = 0) :
    Q2K θ ε a b = PsiK θ ε (yL1 θ a b) (yL2 θ a b) ∧
      ((∃ t ∈ Icc 0 (π - θ - ε), a t ≠ 0 ∨ b t ≠ 0) → Q2K θ ε a b < 0) := by
  have hs : sin θ ≠ 0 := (Teardrop.Angle.sin_pos ⟨h0.le, h1⟩).ne'
  have hq := q2K_eq_psiK h0 h1 hε0 hε1 ha hb haκ hb0
  refine ⟨hq, fun hne => ?_⟩
  rw [hq]
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have l1 : LipI (π - θ - ε) (yL1 θ a b) := LipI.of_contDiff (by unfold yL1; fun_prop)
  have l2 : LipI (π - θ - ε) (yL2 θ a b) := LipI.of_contDiff (by unfold yL2; fun_prop)
  have y20 : yL2 θ a b 0 = 0 := by simp [yL2, hb0]
  have hck' : cos (θ + (π - θ - ε)) = -cos ε := by
    rw [show θ + (π - θ - ε) = π - ε by ring, cos_pi_sub]
  have hsk' : sin (θ + (π - θ - ε)) = sin ε := by
    rw [show θ + (π - θ - ε) = π - ε by ring, sin_pi_sub]
  have yk : sin ε * yL1 θ a b (π - θ - ε) + cos ε * yL2 θ a b (π - θ - ε) = 0 := by
    simp only [yL1, yL2, haκ, hck', hsk']; ring
  have hle := psiKNonpos θ h0 h1 ε hε0 hε1 _ _ l1 l2 y20 yk
  rcases hle.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨t, ht, hab⟩ := hne
  obtain ⟨u1, u2⟩ := psiK_eq_zero h0 h1 hε0 hε1 l1 l2 y20 yk h t ht
  have ea : sin (θ + t) * yL1 θ a b t - cos (θ + t) * yL2 θ a b t =
      a t * (sin (θ + t) * cos t - cos (θ + t) * sin t) / sin θ := by
    simp only [yL1, yL2]; ring
  have eb : sin t * yL1 θ a b t - cos t * yL2 θ a b t =
      b t * (sin (θ + t) * cos t - cos (θ + t) * sin t) / sin θ := by
    simp only [yL1, yL2]; ring
  rw [← sin_sub, add_sub_cancel_right, mul_div_assoc, div_self hs, mul_one, u1, u2] at ea eb
  simp only [mul_zero, sub_zero] at ea eb
  rcases hab with h' | h'
  · exact h' ea.symm
  · exact h' eb.symm

end AngledSofa.Paper.L184
