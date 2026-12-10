import SofaProof.Paper.Ch21_T2121
import SofaProof.Paper.Ch13_T1365

/-!
# Corollary 16.6.2 (Lower bound), as printed

`µ(θ) ≥ G(θ)` for `π/2 < θ ≤ θ₃`, and `µ ≥ T` on `(π/2, π)`. Moreover `µ^c_I ≥ G` on
`(π/2, θ₃]`, and the function `M_lb` equal to `G` on `(π/2, θc]` and to `T` on `(θc, π)`
satisfies `M_lb ≥ M₀` on `(π/2, π)`, with equality only at `θc`.

Here `µ(θ) = sofaConstant θ`, `G(θ) = |G_θ|` with `G_θ = Gobtuse θ` of the specification (the
five-phase sofa on `(π/2, θ₂)`, the three-phase sofa on `[θ₂, θ₃]`), `T(θ) = Tarea θ = |T_θ|`
(Theorem 14.1.3), `M_lb = Obtuse.Mlb`, and `M₀ = G(θc) = T(θc)`. `µ^c_I` is the supremum of the
areas of the connected members of `S_I` (Definition 3.1.2); it is defined here as `mucI`, the
pattern-I analogue of `Obtuse.mucII`.

The proof follows the printed one: `G_θ` is a moving sofa (Theorem 12.4.1 via
`FiveSofa.fiveMoves_of_sigma` on `(π/2, θ₂)`, Theorem 13.6.1(d) `ThreeSofa.theorem_13_6_1_d` on
`[θ₂, θ₃]`), and it lies in `S_I` (Lemma 16.6.1(a), `Obtuse.sofaOfArm_mem_classI`); a translate
of `T_θ` is a moving sofa (Lemma 16.6.1(b), `Teardrop.tearMoves`). The two areas agree at `θc`
(`ObtuseLower.crossing`); `G` decreases strictly on `(π/2, θc]` (Theorems 13.6.5(a) and
13.6.1(e), `ObtuseLower.strictAnti`) and `T` increases strictly (Lemma 14.3.2,
`Monotonicity.Tarea_strictMonoOn`).

## Main results

* `C1662.gobtuse_moves`: `G_θ` is a moving sofa for `π/2 < θ ≤ θ₃`.
* `C1662.mucI`: `µ^c_I(θ)`.
* `C1662.cor1662`: **Corollary 16.6.2**, every clause.
-/

noncomputable section

namespace AngledSofa.Obtuse.C1662

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped ENNReal

/-- `µ^c_I(θ)`, the area supremum over the connected members of `S_I` (Definition 3.1.2). -/
def mucI (θ : ℝ) : ℝ≥0∞ := ⨆ S ∈ {S ∈ classI θ | IsConnected S}, volume S

/-- `M₀ = G(θc)` (equal to `T(θc)` by `M0_eq_tear`). -/
def M0 : ℝ≥0∞ := volume (Gobtuse θc)

theorem M0_eq_tear : M0 = ENNReal.ofReal (Tarea θc) := by
  rw [M0, Ch21.obtuseLower.crossing]
  exact Teardrop.obtuseBounds_tearArea' θc (pi_div_two_lt_θc Ch21.po).le (θc_lt_pi Ch21.po)

theorem θ₃_lt_pi : Theta3.θ₃ < π :=
  Theta3.θ₃_lt_θR.trans_le (ThreeSofa.mem_threePhaseRange_bounds
    (⟨arccos_le_arccos (by norm_num), le_rfl⟩ : Theta3.θR ∈ threePhaseRange)).2.1.le

/-- **`G_θ` is a moving sofa for `π/2 < θ ≤ θ₃`**: Theorem 12.4.1 on `(π/2, θ₂)` and
Theorem 13.6.1(d) on `[θ₂, θ₃]`. -/
theorem gobtuse_moves {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ Theta3.θ₃) :
    ∃ m, IsMovingSofa θ (Gobtuse θ) m := by
  rcases lt_or_ge θ θ₂ with h | h
  · rw [Gobtuse_of_lt h]
    exact FiveSofa.fiveMoves_of_sigma Ch21T.rest.obtuseSigma θ h0 h
  · rw [Gobtuse_of_le h]
    have hθ := ThreeSofa.mem_range_of_le_θ₃ h h1
    exact (ThreeSofa.theorem_13_6_1_d θ _ h h1 (threePhaseSpec_threePhaseAngle Ch21.po hθ)).2.2.2.1

/-- `G_θ ∈ S_I` for `0 < θ < π` (both branches of `Gobtuse` are sofas `sofaOfArm θ f`). -/
theorem gobtuse_mem_classI {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : Gobtuse θ ∈ classI θ := by
  unfold Gobtuse
  split_ifs
  · exact sofaOfArm_mem_classI h0 h1 _
  · exact sofaOfArm_mem_classI h0 h1 _

/-- `|G_θ| ≤ µ(θ)` for `π/2 < θ ≤ θ₃`. -/
theorem G_le_mu {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ Theta3.θ₃) :
    volume (Gobtuse θ) ≤ sofaConstant θ := by
  obtain ⟨m, hm⟩ := gobtuse_moves h0 h1
  exact hm.volume_le_sofaConstant

/-- `T(θ) ≤ µ(θ)` for `π/2 < θ < π`. -/
theorem T_le_mu {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    ENNReal.ofReal (Tarea θ) ≤ sofaConstant θ := by
  obtain ⟨m, hm⟩ := Teardrop.tearMoves θ h0.le h1
  have hv : volume (placedTeardrop θ) = ENNReal.ofReal (Tarea θ) := by
    unfold placedTeardrop
    rw [volume_translate]
    exact Teardrop.obtuseBounds_tearArea' θ h0.le h1
  rw [← hv]
  exact hm.volume_le_sofaConstant

/-- `|G_θ| ≤ µ^c_I(θ)` for `π/2 < θ ≤ θ₃`. -/
theorem G_le_mucI {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ Theta3.θ₃) :
    volume (Gobtuse θ) ≤ mucI θ := by
  obtain ⟨m, hm⟩ := gobtuse_moves h0 h1
  have hmem : Gobtuse θ ∈ {S ∈ classI θ | IsConnected S} :=
    ⟨gobtuse_mem_classI (by linarith [pi_pos]) (h1.trans_lt θ₃_lt_pi), hm.isConnected⟩
  exact le_iSup₂ (f := fun S (_ : S ∈ {S ∈ classI θ | IsConnected S}) => volume S) _ hmem

/-- `M_lb(θ) ≥ M₀` on `(π/2, π)`, with equality only at `θc`. -/
theorem M0_le_Mlb {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    M0 ≤ Mlb θ ∧ (Mlb θ = M0 ↔ θ = θc) := by
  have hc0 := pi_div_two_lt_θc Ch21.po
  have hc1 := θc_lt_pi Ch21.po
  rcases lt_trichotomy θ θc with h | h | h
  · -- `G` decreases strictly on `(π/2, θc]`
    have hlt : M0 < Mlb θ := by
      rw [Mlb_of_le h.le, M0]
      exact Ch21.obtuseLower.strictAnti ⟨h0, h.le⟩ ⟨hc0, le_rfl⟩ h
    exact ⟨hlt.le, ⟨fun he => absurd he hlt.ne', fun he => absurd he h.ne⟩⟩
  · subst h
    rw [Mlb_of_le le_rfl]
    exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · -- `T` increases strictly
    have hlt : M0 < Mlb θ := by
      rw [Mlb_eq_tear Ch21.po Ch21.obtuseLower.crossing h.le h1, M0_eq_tear]
      exact (ENNReal.ofReal_lt_ofReal_iff (Monotonicity.Tarea_pos h0.le h1)).2
        (Monotonicity.Tarea_strictMonoOn ⟨hc0.le, hc1⟩ ⟨h0.le, h1⟩ h)
    exact ⟨hlt.le, ⟨fun he => absurd he hlt.ne', fun he => absurd he h.ne'⟩⟩

/-- **Corollary 16.6.2 (Lower bound).** `µ(θ) ≥ G(θ)` for `π/2 < θ ≤ θ₃`, and `µ ≥ T` on
`(π/2, π)`. Moreover `µ^c_I ≥ G` on `(π/2, θ₃]`, and the function `M_lb` equal to `G` on
`(π/2, θc]` and to `T` on `(θc, π)` satisfies `M_lb ≥ M₀ = G(θc) = T(θc)` on `(π/2, π)`, with
equality only at `θc`. -/
theorem cor1662 :
    (∀ θ : ℝ, π / 2 < θ → θ ≤ Theta3.θ₃ → volume (Gobtuse θ) ≤ sofaConstant θ) ∧
    (∀ θ : ℝ, π / 2 < θ → θ < π → ENNReal.ofReal (Tarea θ) ≤ sofaConstant θ) ∧
    (∀ θ : ℝ, π / 2 < θ → θ ≤ Theta3.θ₃ → volume (Gobtuse θ) ≤ mucI θ) ∧
    (∀ θ : ℝ, π / 2 < θ → θ < π →
      Mlb θ = if θ ≤ θc then volume (Gobtuse θ) else ENNReal.ofReal (Tarea θ)) ∧
    M0 = volume (Gobtuse θc) ∧ M0 = ENNReal.ofReal (Tarea θc) ∧
    ∀ θ : ℝ, π / 2 < θ → θ < π → M0 ≤ Mlb θ ∧ (Mlb θ = M0 ↔ θ = θc) := by
  refine ⟨fun θ h0 h1 => G_le_mu h0 h1, fun θ h0 h1 => T_le_mu h0 h1,
    fun θ h0 h1 => G_le_mucI h0 h1, fun θ h0 h1 => ?_, rfl, M0_eq_tear,
    fun θ h0 h1 => M0_le_Mlb h0 h1⟩
  split_ifs with h
  · exact Mlb_of_le h
  · rw [Mlb_of_lt (not_le.1 h)]
    exact Teardrop.obtuseBounds_tearArea' θ h0.le h1

end AngledSofa.Obtuse.C1662
