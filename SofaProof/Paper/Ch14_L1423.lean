import SofaProof.Teardrop.Shape
import SofaProof.Obtuse.PatternII.EdgeBound

/-!
# Lemma 14.2.3 (The edges and the minimum radius)

**Lemma 14.2.3.** For `θ ∈ [π/2, π)` put `a = |c|` and
`Ξ(θ) = (2 + c)(1 − 2c) cos X + σ̂ (1 + 2c) sin X`.
Then `m ≥ 0` and the two horizontal edges `[q(0), A(γ)]` and `[q(γ), C(0)]` have the same
length `ℓ = A(γ)_x − q_{0,x}`. In fact
`2 s ℓ = 2 s² min_{[0,γ]} ϱ_A = 2 s² ϱ_A(0) = Ξ / ((2 + c) Φ₊) ≥ 1/(1 + a)` (⋆).
The reflected radius `ϱ_C` has the same minimum at `γ`. In particular
`Ξ ≥ (2 − a) Φ₊ / (1 + a) > 0`.

All objects are those of Definition 14.1.2 in the specification (`Teardrop.ρA`, `Teardrop.ρC`,
`Teardrop.A`, `Teardrop.C`, `Teardrop.q`, `Teardrop.m`, `Teardrop.X`, `Teardrop.χ`,
`Teardrop.sigmaHat`), with `c = cos θ`, `s = sin θ`, `γ = π − θ`, `Φ₊ = cos X + χ sin X` and
`q_{0,x} = −(2 − c)/(2s)` (`Teardrop.q0x`). The minimum is stated both as `IsMinOn` and as the
infimum `sInf (ϱ_A '' [0, γ])`.

The proof reuses `Teardrop.Angle.ρA_ge_zero` (the minimum is at `0`), the contact relations
(`Teardrop.Angle.Ax_end`, `Cx_zero`, …) and, for `π/2 < θ`, the bound (⋆) in the form
`Obtuse.LossRescale.edge_star` (which goes through Lemmas 14.2.1 and 14.2.2); the case
`θ = π/2` (`a = 0`, `m = 0`, `ϱ_A ≡ 1/2`) is checked directly. We also record the identity
(14.8) of the proof: `r∗ = (s²/2)(ϱ_A(γ) − ϱ_A(0)) = s² m χ sin X = 3a/(2n)` with
`n = 2 − a + σ̂ cot X`.
-/

noncomputable section

namespace AngledSofa.Paper.L1423

open Real Set Teardrop

/-- `Ξ(θ) = (2 + c)(1 − 2c) cos X + σ̂ (1 + 2c) sin X` (Lemma 14.2.3). -/
def xi (θ : ℝ) : ℝ :=
  (2 + cos θ) * (1 - 2 * cos θ) * cos (X θ) + sigmaHat θ * (1 + 2 * cos θ) * sin (X θ)

/-- `Φ₊ = cos X + χ sin X` (Definition 14.1.2). -/
def phiP (θ : ℝ) : ℝ := cos (X θ) + χ θ * sin (X θ)

/-- The common length `ℓ = A(γ)_x − q_{0,x}` of the two horizontal edges (Lemma 14.2.3). -/
def ell (θ : ℝ) : ℝ := A θ (π - θ) 0 - q0x θ

variable {θ : ℝ}

/-- `2 s² ϱ_A(0) = Ξ / ((2 + c) Φ₊)`. -/
theorem two_sin_sq_ρA_zero (h : Angle θ) :
    2 * sin θ ^ 2 * ρA θ 0 = xi θ / ((2 + cos θ) * phiP θ) := by
  have hΦ := h.Φ_pos
  have h2 := two_add_cos_pos θ
  have hs := h.sin_pos
  have hχ := χ_mul_two_sub_cos θ
  have hsc : sin θ ^ 2 = 1 - cos θ ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  rw [h.ρA_zero_eq, m, xi, phiP, ← hχ]
  field_simp
  rw [hsc]
  ring

/-- The identity (14.8): `r∗ = (s²/2)(ϱ_A(γ) − ϱ_A(0)) = s² m χ sin X = 3a/(2n)`,
`n = 2 − a + σ̂ cot X`. -/
theorem r_star (h : Angle θ) :
    sin θ ^ 2 / 2 * (ρA θ (π - θ) - ρA θ 0) = sin θ ^ 2 * m θ * χ θ * sin (X θ) ∧
    sin θ ^ 2 * m θ * χ θ * sin (X θ) =
      3 * -cos θ / (2 * (2 - -cos θ + sigmaHat θ * (cos (X θ) / sin (X θ)))) := by
  have hΦ := h.Φ_pos
  have h2 := two_add_cos_pos θ
  have hs := h.sin_pos
  have hsX := h.sin_X_pos
  have hσ := h.sigmaHat_pos
  have hχ := sigmaHat_mul_χ θ
  constructor
  · have e : ρA θ (π - θ) = 1 / (2 + cos θ) + m θ * (cos (X θ) + χ θ * sin (X θ)) := by
      rw [ρA, show ν θ * (π - θ - (π - θ) / 2) = X θ by rw [← h.ν_mul_half_gamma]; ring]
    rw [e, h.ρA_zero_eq]
    ring
  · have hn : 2 - -cos θ + sigmaHat θ * (cos (X θ) / sin (X θ)) =
        sigmaHat θ * (cos (X θ) + χ θ * sin (X θ)) / sin (X θ) := by
      field_simp
      linear_combination (-sin (X θ)) * hχ
    rw [hn, m]
    field_simp
    linear_combination (-cos θ) * hχ

/-- **Lemma 14.2.3** (The edges and the minimum radius), in full. For `π/2 ≤ θ < π`, with
`a = −c`, `γ = π − θ`:

* `m ≥ 0`;
* the edges `[q(0), A(γ)]` and `[q(γ), C(0)]` are horizontal (`A(γ)_y = q(0)_y`,
  `C(0)_y = q(γ)_y`), with `q(0)_x = q(γ)_x = q_{0,x}`, and both have length
  `ℓ = A(γ)_x − q_{0,x}`;
* (⋆): `2 s ℓ = 2 s² min_{[0,γ]} ϱ_A = 2 s² ϱ_A(0) = Ξ/((2 + c) Φ₊) ≥ 1/(1 + a)`, the minimum
  of `ϱ_A` on `[0, γ]` being attained at `0`;
* `ϱ_C` has the same minimum, attained at `γ`;
* `Ξ ≥ (2 − a) Φ₊/(1 + a) > 0`. -/
theorem lemma_14_2_3 (h0 : π / 2 ≤ θ) (h1 : θ < π) :
    0 ≤ m θ ∧
    (A θ (π - θ) 1 = q θ 0 1 ∧ C θ 0 1 = q θ (π - θ) 1) ∧
    (q θ 0 0 = q0x θ ∧ q θ (π - θ) 0 = q0x θ) ∧
    (A θ (π - θ) 0 - q θ 0 0 = ell θ ∧ C θ 0 0 - q θ (π - θ) 0 = ell θ) ∧
    (2 * sin θ * ell θ = 2 * sin θ ^ 2 * sInf (ρA θ '' Icc 0 (π - θ)) ∧
      IsMinOn (ρA θ) (Icc 0 (π - θ)) 0 ∧ sInf (ρA θ '' Icc 0 (π - θ)) = ρA θ 0 ∧
      2 * sin θ ^ 2 * ρA θ 0 = xi θ / ((2 + cos θ) * phiP θ) ∧
      1 / (1 + -cos θ) ≤ xi θ / ((2 + cos θ) * phiP θ)) ∧
    (IsMinOn (ρC θ) (Icc 0 (π - θ)) (π - θ) ∧ ρC θ (π - θ) = ρA θ 0) ∧
    ((2 - -cos θ) * phiP θ / (1 + -cos θ) ≤ xi θ ∧ 0 < (2 - -cos θ) * phiP θ / (1 + -cos θ)) := by
  have h : Angle θ := ⟨h0, h1⟩
  have hs := h.sin_pos
  have hΦ : 0 < phiP θ := h.Φ_pos
  have h2 := two_add_cos_pos θ
  have ha1 : 0 < 1 + -cos θ := by linarith [h.cos_nonpos]
  have hell : ell θ = sin θ * ρA θ 0 := by rw [ell, A_eq]; simp [h.Ax_end]
  have hmin : IsMinOn (ρA θ) (Icc 0 (π - θ)) 0 := fun t ht => h.ρA_ge_zero ht.1 ht.2
  have hinf : sInf (ρA θ '' Icc 0 (π - θ)) = ρA θ 0 :=
    IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, h.gamma_pos.le⟩, rfl⟩,
      by rintro _ ⟨t, ht, rfl⟩; exact h.ρA_ge_zero ht.1 ht.2⟩
  have hXi := two_sin_sq_ρA_zero h
  -- (⋆): `2 s² ϱ_A(0) ≥ 1/(1 + a)`
  have hstar : 1 / (1 + -cos θ) ≤ 2 * sin θ ^ 2 * ρA θ 0 := by
    rcases h0.eq_or_lt with he | hlt
    · subst he
      rw [ρA_pi_div_two, sin_pi_div_two, cos_pi_div_two]
      norm_num
    · have := Obtuse.LossRescale.edge_star h hlt
      rw [div_le_iff₀ ha1]
      nlinarith
  refine ⟨h.m_nonneg, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, hmin, hinf, hXi, hXi ▸ hstar⟩,
    ⟨fun t ht => ?_, ρC_end θ⟩, ⟨?_, ?_⟩⟩
  · simp [A_eq, q_eq, h.Ay_end, qy_zero]
  · simp [C_eq, q_eq, h.Cy_zero, h.qy_end]
  · simp [q_eq, qx_zero]
  · simp [q_eq, h.qx_end]
  · simp [ell, q_eq, qx_zero]
  · rw [hell]; simp [C_eq, q_eq, h.Cx_zero, h.qx_end]
  · rw [hinf, hell]; ring
  · rw [ρC_end]; exact h.ρC_ge_zero ht.1 ht.2
  · -- `Ξ = (2 + c) Φ₊ · 2 s² ϱ_A(0) ≥ (2 + c) Φ₊ / (1 + a)`
    have e : xi θ = (2 + cos θ) * phiP θ * (2 * sin θ ^ 2 * ρA θ 0) := by
      rw [hXi]; field_simp
    rw [e, show 2 - -cos θ = 2 + cos θ by ring, mul_div_assoc]
    have := mul_le_mul_of_nonneg_left hstar (by positivity : (0 : ℝ) ≤ (2 + cos θ) * phiP θ)
    calc (2 + cos θ) * (phiP θ / (1 + -cos θ)) = (2 + cos θ) * phiP θ * (1 / (1 + -cos θ)) := by
          ring
      _ ≤ _ := this
  · have : (0 : ℝ) < 2 - -cos θ := by linarith
    positivity

end AngledSofa.Paper.L1423
