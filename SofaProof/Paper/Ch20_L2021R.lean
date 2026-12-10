import SofaProof.Obtuse.PatternI.C2076Lem2021

/-!
# Lemma 20.2.1 (first variation), on the full obtuse range `π/2 < θ < π`

`Lem2021` (`C2076Props.lean`) states Lemma 20.2.1 for `π/2 < θ ≤ θc`. Its proof
(`lem2021`, `C2076Lem2021.lean`) uses `θ ≤ θc` only to get `θ < π`. Here we state the lemma
with the hypothesis `π/2 < θ < π` in place of `π/2 < θ ≤ θc` (`Lem2021R`), and prove it from
the same two halves `L2021.al_main` and `L2021.be_main`.

"Let `K` satisfy (20.4) and `t ∈ Θ_n`. Then `σ^exp ≤ H¹(U_t) + εδ`. If `q_K(t) · e₂ < 0`, then
`σ^exp ≤ εδ`. The mirror statements hold for the sides with normals `β(t)` and the rays
`q_K(t) + λ v_β(t)`." Here `σ^exp = H¹(e_K(α(t)) ∖ cl N_n(K))`, `r_t(λ) = q_K(t) − λ v_α(t)`,
`Θ'_t = {t − δ, t + δ} ∩ Θ_n`, `U_t = {λ ≥ 0 : r_t(λ) ∉ W_K(u) for all u ∈ Θ'_t}`, `δ = θ/n`,
`n = 2^{k+2}`.

## Main statements

* `Lem2021R`, `lem2021R : Lem2021R`: **Lemma 20.2.1** for `π/2 < θ < π`.
* `lem2021_of_lem2021R`: it implies the repository's `Lem2021`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-- **Lemma 20.2.1** (first variation) for `π/2 < θ < π`: the statement of `Lem2021` with
`θ < π` in place of `θ ≤ θc`. -/
def Lem2021R : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ (k : ℕ) (ε : ℝ) (K : Set ℝ²),
    IsPolyCapO θ (2 ^ (k + 2)) K → 0 ≤ ε → FirstVar204 θ (2 ^ (k + 2)) ε K →
    ∀ t ∈ meshO θ (2 ^ (k + 2)),
      (expLenN θ (2 ^ (k + 2)) K {al θ t} ≤
          volume {l : ℝ | 0 ≤ l ∧ ∀ w ∈ meshO θ (2 ^ (k + 2)),
            (w = t - θ / 2 ^ (k + 2) ∨ w = t + θ / 2 ^ (k + 2)) →
              innerC θ K t - l • v (al θ t) ∉ wedgeS θ K w} +
            ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))) ∧
        (cornerH θ K t < 0 →
          expLenN θ (2 ^ (k + 2)) K {al θ t} ≤ ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))))) ∧
      (expLenN θ (2 ^ (k + 2)) K {be t} ≤
          volume {l : ℝ | 0 ≤ l ∧ ∀ w ∈ meshO θ (2 ^ (k + 2)),
            (w = t - θ / 2 ^ (k + 2) ∨ w = t + θ / 2 ^ (k + 2)) →
              innerC θ K t + l • v (be t) ∉ wedgeS θ K w} +
            ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))) ∧
        (cornerH θ K t < 0 →
          expLenN θ (2 ^ (k + 2)) K {be t} ≤ ENNReal.ofReal (ε * (θ / 2 ^ (k + 2)))))

open L2021 in
/-- **Lemma 20.2.1** (first variation), for `π/2 < θ < π`. -/
theorem lem2021R : Lem2021R := by
  intro θ h0 hπ k ε K hK hε hFV t ht
  have hn : 2 ≤ 2 ^ (k + 2) :=
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcast : ((2 ^ (k + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 2) := by push_cast; ring
  have ha := al_main h0 hπ hn hK hε hFV ht
  have hb := be_main h0 hπ hn hK hε hFV ht
  simp only [Uset, UsetB, hcast] at ha hb
  exact ⟨ha, hb⟩

/-- `Lem2021R` contains the repository's statement `Lem2021` (`θ ≤ θc` gives `θ < π`). -/
theorem lem2021_of_lem2021R (h : Lem2021R) : Lem2021 := fun θ h0 h1 =>
  h θ h0 (h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti))

end AngledSofa.Obtuse.PatternI.C2076
