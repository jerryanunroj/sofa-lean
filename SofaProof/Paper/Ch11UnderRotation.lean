import SofaProof.Paper.Ch11PartialNiche

/-!
# Theorem 11.4.1 (under-rotation bound)

For `0 < ω < θ < π/2` put `Q*_I(θ, ω) = 1/s + (e^{kω} − 1)/(s c²) − ω/c` (`FnP.QstarI`), and
`Q_ω(K) = |K| − J(q_K|[0, ω])` (`Qone θ ω K`).

* (a) `Q_ω(K) ≤ Q*_I(θ, ω)` for every ω-cap `K` (`qone_le_QstarI`: Lemma 8.3.2,
  Theorem 8.4.5(a) and Proposition 8.4.3 for a partial turn, files `Ch11PartialArea.lean` and
  `Ch11PartialFunctional.lean`).
* (b) If `t ↦ q_K(t)₁` is nonincreasing on `[0, ω]` (WI), then `A_ω(K) ≤ Q_ω(K)`
  (`areaθ_le_qone_partial`: Lemma 8.2.1 for a partial turn, `Ch11PartialNiche.lean`).
* (c) `A₁(θ) − Q*_I(θ, ω) ≥ ε c/s² > 0` with `ε = θ − ω`; `∂_ω Q*_I = (e^{kω} − s²)/(s² c) > 0`;
  `Q*_I(θ, θ) = A₁(θ)` (`thm1141c`).

The statement is `AngledSofa.Paper.thm1141`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute

variable {θ ω : ℝ}

/-- **Theorem 11.4.1(c)**: `A₁(θ) − Q*_I(θ, ω) ≥ ε c/s² > 0`,
`∂_ω Q*_I(θ, ω) = (e^{kω} − s²)/(s² c) > 0`, and `Q*_I(θ, θ) = A₁(θ)`. -/
theorem thm1141c (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) :
    ((θ - ω) * cos θ / sin θ ^ 2 ≤ A₁ θ - FnP.QstarI θ ω ∧ 0 < (θ - ω) * cos θ / sin θ ^ 2) ∧
      HasDerivAt (fun w => FnP.QstarI θ w)
        ((exp (ω * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ ^ 2 * cos θ)) ω ∧
      0 < (exp (ω * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ ^ 2 * cos θ) ∧
      FnP.QstarI θ θ = A₁ θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (hω0.trans hωθ) (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hsc := sin_sq_add_cos_sq θ
  have hk : 0 < cos θ / sin θ := div_pos hc hs
  have hA := A₁_eq hs.ne' hc.ne'
  have hs2 : sin θ ^ 2 < 1 := by nlinarith
  have hE1 : 1 ≤ exp (ω * (cos θ / sin θ)) := one_le_exp (by positivity)
  refine ⟨⟨?_, by have : 0 < θ - ω := by linarith
                  positivity⟩, ?_, ?_, ?_⟩
  · -- `e^{kθ} − e^{kω} = e^{kω}(e^{kε} − 1) ≥ kε`
    have hsplit : exp (θ * (cos θ / sin θ)) =
        exp (ω * (cos θ / sin θ)) * exp ((θ - ω) * (cos θ / sin θ)) := by
      rw [← exp_add]; ring_nf
    have h1 := add_one_le_exp ((θ - ω) * (cos θ / sin θ))
    have hkε : 0 ≤ (θ - ω) * (cos θ / sin θ) := by
      have : 0 ≤ θ - ω := by linarith
      positivity
    have hdiff : (θ - ω) * (cos θ / sin θ) ≤
        exp (θ * (cos θ / sin θ)) - exp (ω * (cos θ / sin θ)) := by
      rw [hsplit]
      nlinarith [mul_le_mul_of_nonneg_right hE1 (show 0 ≤ exp ((θ - ω) * (cos θ / sin θ)) - 1
        by linarith)]
    rw [hA, FnP.QstarI]
    have hsc2 : 0 < sin θ * cos θ ^ 2 := by positivity
    have key : (θ - ω) * (cos θ / sin θ) / (sin θ * cos θ ^ 2) ≤
        (exp (θ * (cos θ / sin θ)) - exp (ω * (cos θ / sin θ))) / (sin θ * cos θ ^ 2) :=
      div_le_div_of_nonneg_right hdiff hsc2.le
    have e1 : (θ - ω) * (cos θ / sin θ) / (sin θ * cos θ ^ 2) - (θ - ω) / cos θ =
        (θ - ω) * cos θ / sin θ ^ 2 := by
      field_simp
      linear_combination (-(θ - ω)) * hsc
    have e2 : 1 / sin θ + (exp (θ * (cos θ / sin θ)) - 1) / (sin θ * cos θ ^ 2) - θ / cos θ -
        (1 / sin θ + (exp (ω * (cos θ / sin θ)) - 1) / (sin θ * cos θ ^ 2) - ω / cos θ) =
        (exp (θ * (cos θ / sin θ)) - exp (ω * (cos θ / sin θ))) / (sin θ * cos θ ^ 2) -
          (θ - ω) / cos θ := by
      field_simp; ring
    rw [e2, ← e1]
    linarith
  · have h := ((((hasDerivAt_id ω).mul_const (cos θ / sin θ)).exp.sub_const 1).div_const
      (sin θ * cos θ ^ 2)).const_add (1 / sin θ) |>.sub ((hasDerivAt_id ω).div_const (cos θ))
    unfold FnP.QstarI
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  · apply div_pos (by linarith) (by positivity)
  · rw [hA]; rfl

/-- **Theorem 11.4.1** (under-rotation bound). Let `0 < ω < θ < π/2` and
`Q*_I(θ, ω) = 1/s + (e^{kω} − 1)/(s c²) − ω/c`.
(a) `Q_ω(K) ≤ Q*_I(θ, ω)` for every ω-cap `K`.
(b) If `t ↦ q_K(t)₁` is nonincreasing on `[0, ω]` (WI), then `A_ω(K) ≤ Q_ω(K)`.
(c) `A₁(θ) − Q*_I(θ, ω) ≥ ε c/s² > 0`. Moreover `∂_ω Q*_I = (e^{kω} − s²)/(s² c) > 0` and
`Q*_I(θ, θ) = A₁(θ)`. -/
theorem thm1141 (hω0 : 0 < ω) (hωθ : ω < θ) (hθ1 : θ < π / 2) :
    (∀ K : Set ℝ², IsCapθ θ ω K → Qone θ ω K ≤ FnP.QstarI θ ω) ∧
    (∀ K : Set ℝ², IsCapθ θ ω K → WIθ θ ω K → areaθ θ ω K ≤ Qone θ ω K) ∧
    (((θ - ω) * cos θ / sin θ ^ 2 ≤ A₁ θ - FnP.QstarI θ ω ∧ 0 < (θ - ω) * cos θ / sin θ ^ 2) ∧
      HasDerivAt (fun w => FnP.QstarI θ w)
        ((exp (ω * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ ^ 2 * cos θ)) ω ∧
      0 < (exp (ω * (cos θ / sin θ)) - sin θ ^ 2) / (sin θ ^ 2 * cos θ) ∧
      FnP.QstarI θ θ = A₁ θ) :=
  ⟨fun _ hK => qone_le_QstarI hω0 hωθ hθ1 hK,
    fun _ hK hWI => areaθ_le_qone_partial hω0 hωθ hθ1 hK hWI, thm1141c hω0 hωθ hθ1⟩

end AngledSofa.Paper
