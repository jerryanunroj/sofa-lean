import SofaProof.Obtuse.PatternI.C2076Thm2042Main
import SofaProof.Obtuse.PatternI.S1959Lem1952

/-!
# The end values (19.3) of a regular cap

`Eq1913 θ` (`S1959Lem1952.lean`): every regular cap has `F(0) = G(θ) = c/s²`.

This needs only regularity. A regular cap is grounded, and Lemma 20.5.1 (`lem2051`) puts the
floor vertices on the end faces: `V_R ∈ e_K(α(0))`, `V_L ∈ e_K(β(θ))`. Regularity excludes atoms
at `α(0), β(θ) ∈ J ∖ {π/2}`, so these faces are the single points `V_R`, `V_L`, and
`e⁻_K(α(0)) = V_R · v_α(0)`, `e⁺_K(β(θ)) = V_L · v_β(θ)`. With `q₂(0) = b(0) − 1 = 0` and
`q(0) · u_α(0) = a(0) − 1` (Lemma 2.4.2) this gives `sF(0) = (q(0) − V_R) · v_α(0) = c/s`, and
likewise `sG(θ) = (V_L − q(θ)) · v_β(θ) = c/s`. This is the computation behind (19.3) and the
end values of Theorem 20.4.2(b).

## Main statements

* `endValues_of_regular`: `F(0) = G(θ) = c/s²` for a regular cap, `π/2 < θ < π`.
* `eq1913 : ∀ θ, π/2 < θ → θ ≤ θc → Eq1913 θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse C2076 C2076.Arms
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- **The end values (19.3)**: a regular cap has `F(0) = G(θ) = c/s²`. -/
theorem endValues_of_regular (h1 : π / 2 < θ) (h2 : θ < π) (hR : IsRegularCapI θ K) :
    armF θ K 0 = cos θ / sin θ ^ 2 ∧ armG θ K θ = cos θ / sin θ ^ 2 := by
  have hθ : 0 < θ := by linarith [pi_pos]
  have hs := sin_ne_zero_of_obtuse h1 h2
  have hc := one_add_cos_ne_zero_of_obtuse h1 h2
  have hK := hR.isCap
  have hKc := hK.isCompact
  have hne := hK.nonempty
  obtain ⟨-, hVR, hVL, -, -⟩ := lem2051 θ h1 h2 K hK hR.grounded
  have hα0 : al θ 0 ∈ Jθ θ \ {π / 2} := ⟨al_mem_Jθ ⟨le_rfl, hθ.le⟩, by
    simp only [al, mem_singleton_iff]; linarith⟩
  have hβθ : be θ ∈ Jθ θ \ {π / 2} := ⟨be_mem_Jθ ⟨hθ.le, le_rfl⟩, by
    simp only [be, mem_singleton_iff]; linarith⟩
  have hVRe := edgeMin_eq_of_mem hKc hVR (edgeLength_eq_zero_of_ac hKc hne hR.ac hα0)
  have hVLe := edgeMin_eq_of_mem hKc hVL (edgeLength_eq_zero_of_ac hKc hne hR.ac hβθ)
  have hbe0 : be 0 = π / 2 := by simp [be]
  have halθ : al θ θ = π / 2 := by simp [al]
  have htop := hK.supp_top
  constructor
  · have hd : ⟪innerC θ K 0 - VR K, v (al θ 0)⟫ = cos θ / sin θ := by
      rw [inner_v_al_eq hs, inner_sub_left, inner_sub_left, inner_innerC_u_al hs hc,
        inner_innerC_u_be hs hc, hVR.2, hbe0, htop, inner_u_pi_div_two]
      simp only [VR, vec_coord_one]
      ring
    rw [armF, hVRe.1, ← inner_sub_left, hd]
    field_simp
  · have hd : ⟪VL K - innerC θ K θ, v (be θ)⟫ = cos θ / sin θ := by
      rw [inner_v_be_eq hs, inner_sub_left, inner_sub_left, inner_innerC_u_al hs hc,
        inner_innerC_u_be hs hc, hVL.2, halθ, htop, inner_u_pi_div_two]
      simp only [VL, vec_coord_one]
      ring
    rw [armG, hVLe.2, ← inner_sub_left, hd]
    field_simp

theorem eq1913_of_lt_pi (h1 : π / 2 < θ) (h2 : θ < π) : Eq1913 θ :=
  fun _ hR => endValues_of_regular h1 h2 hR

/-- **(19.3)** for `π/2 < θ ≤ θc`. -/
theorem eq1913 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Eq1913 θ := fun _ h1 hc =>
  eq1913_of_lt_pi h1 (hc.trans_lt (θc_lt_θq.trans θq_lt_pi))

end AngledSofa.Obtuse.PatternI
