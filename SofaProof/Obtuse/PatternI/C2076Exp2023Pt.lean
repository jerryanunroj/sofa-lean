import SofaProof.Obtuse.PatternI.C2076Exp2023Lim

/-!
# Theorem 20.2.3(b): the pointwise limit of the node bounds

Suppose that along a sequence of nodes the exact node bounds of `C2076Exp2023Node.lean` hold.
Suppose also that the arm quantities converge: `sG_r, sG_l → X₀`, `sF_r → Y₀`, `q₂ → q₀`, with
`ε → 0` and `δ → 0⁺`. Then the node masses are eventually at most `(ρ + η) δ` for every `η > 0`.
Here `ρ = lawRaw (X₀/s) (Y₀/s) q₀` is the pointwise bound of Theorem 20.2.3(b):

* `Λ(G)` always;
* `G⁻` if `F < 0`;
* `Λ⁺(G)` if `F > 0`;
* `0` if `q₂ < 0`.

This is the expansion of (20.5) in `δ` in the proof of Theorem 20.2.3(b). The statement is
symmetric, so it serves both the `α`-sides and the `β`-sides.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Filter Topology
open scoped ENNReal

/-- The pointwise bound of Theorem 20.2.3(b) in terms of the arm values `G`, `F` and the corner
height `q`. -/
def lawRaw (G F q : ℝ) : ℝ :=
  if q < 0 then 0 else
    min (lawAbs G) (min (if F < 0 then max (-G) 0 else lawAbs G)
      (if 0 < F then lawPlus G else lawAbs G))

theorem lawAbs_nonneg (x : ℝ) : 0 ≤ lawAbs x :=
  (abs_nonneg x).trans (le_max_left _ _)

theorem lawPlus_nonneg (x : ℝ) : 0 ≤ lawPlus x :=
  (le_max_right x 0).trans (le_max_left _ _)

theorem lawRaw_nonneg (G F q : ℝ) : 0 ≤ lawRaw G F q := by
  unfold lawRaw
  split_ifs <;> simp [lawAbs_nonneg, lawPlus_nonneg]

theorem lawRaw_le_lawAbs (G F q : ℝ) : lawRaw G F q ≤ lawAbs G := by
  unfold lawRaw
  split_ifs <;> first | exact lawAbs_nonneg G | exact min_le_left _ _

theorem lawRaw_le_neg (G F q : ℝ) (hF : F < 0) : lawRaw G F q ≤ max (-G) 0 := by
  unfold lawRaw
  split_ifs <;>
    first
    | exact le_max_right _ _
    | exact (min_le_right _ _).trans (min_le_left _ _)

theorem lawRaw_le_plus (G F q : ℝ) (hF : 0 < F) : lawRaw G F q ≤ lawPlus G := by
  unfold lawRaw
  split_ifs <;>
    first
    | exact (min_le_right _ _).trans (min_le_right _ _)
    | exact lawPlus_nonneg G

theorem lawRaw_of_neg (G F q : ℝ) (hq : q < 0) : lawRaw G F q = 0 := by
  unfold lawRaw; rw [if_pos hq]

section Pointwise

variable {ι : Type*} {l : Filter ι} {δ ε Xr Xl Y q : ι → ℝ} {m : ι → ℝ≥0∞} {θ X0 Y0 q0 : ℝ}

/-- An eventual real bound gives an eventual `ofReal` bound. -/
theorem eventually_ofReal {B : ι → ℝ} {L0 : ℝ} (hδ : Tendsto δ l (𝓝[>] 0))
    (hB : Tendsto (fun i => B i / δ i) l (𝓝 L0)) (hm : ∀ᶠ i in l, m i ≤ ENNReal.ofReal (B i))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, m i ≤ ENNReal.ofReal ((L0 + η) * δ i) := by
  filter_upwards [hm, eventually_le_mul hδ hB hη] with i h1 h2
  exact h1.trans (ENNReal.ofReal_le_ofReal h2)

/-- **The pointwise limit of the node bounds** (the expansion of (20.5)). -/
theorem eventually_mass_le (hδ : Tendsto δ l (𝓝[>] 0)) (hθ : 0 < sin θ)
    (hε : Tendsto ε l (𝓝 0)) (hXr : Tendsto Xr l (𝓝 X0)) (hXl : Tendsto Xl l (𝓝 X0))
    (hY : Tendsto Y l (𝓝 Y0)) (hq : Tendsto q l (𝓝 q0))
    (hboth : ∀ᶠ i in l, m i ≤ ENNReal.ofReal (nb2
      (max 0 (max ((1 - cos (δ i) - sin (δ i) * Xr i) / sin (θ + δ i))
        ((1 - cos (δ i) + sin (δ i) * Xl i) / sin (θ - δ i)))) (ε i * δ i) (δ i)))
    (hplus : ∀ᶠ i in l, (1 - cos (δ i) - sin (δ i) * Xr i) / sin (θ + δ i) ≤ Y i + tanH (δ i) →
      m i ≤ ENNReal.ofReal (nb2 (max 0 ((1 - cos (δ i) + sin (δ i) * Xl i) / sin (θ - δ i)))
        (ε i * δ i) (δ i)))
    (hminus : ∀ᶠ i in l, Y i + tanH (δ i) ≤ 0 →
      m i ≤ ENNReal.ofReal (max 0 ((1 - cos (δ i) - sin (δ i) * Xr i) / sin (θ + δ i)) +
        ε i * δ i))
    (hlow : ∀ᶠ i in l, q i < 0 → m i ≤ ENNReal.ofReal (ε i * δ i))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, m i ≤ ENNReal.ofReal ((lawRaw (X0 / sin θ) (Y0 / sin θ) q0 + η) * δ i) := by
  set G := X0 / sin θ with hG
  have hpos := eventually_pos_of_right hδ
  have hlp := tendsto_lp_div hδ hXr hθ.ne'
  have hlm := tendsto_lm_div hδ hXl hθ.ne'
  rw [neg_div, ← hG] at hlp
  rw [← hG] at hlm
  have he : Tendsto (fun i => ε i * δ i / δ i) l (𝓝 0) := by
    refine hε.congr' ?_
    filter_upwards [hpos] with i hi
    field_simp
  -- The four bounds.
  have bA : ∀ᶠ i in l, m i ≤ ENNReal.ofReal ((lawAbs G + η) * δ i) := by
    have h1 := tendsto_max0_div hδ (tendsto_max_div hδ hlp hlm)
    have h2 := tendsto_nb2_div hδ h1 he
    have e : max (max 0 (max (-G) G)) ((max 0 (max (-G) G) + 1) / 2) = lawAbs G := by
      have : max 0 (max (-G) G) = |G| := by
        rw [max_comm (-G) G, ← abs_eq_max_neg, max_eq_right (abs_nonneg G)]
      rw [this, lawAbs, add_comm]
    rw [e] at h2
    exact eventually_ofReal hδ h2 hboth hη
  have bLow : q0 < 0 → ∀ᶠ i in l, m i ≤ ENNReal.ofReal ((0 + η) * δ i) := by
    intro hq0
    have hev : ∀ᶠ i in l, q i < 0 := hq.eventually (gt_mem_nhds hq0)
    refine eventually_ofReal hδ he ?_ hη
    filter_upwards [hlow, hev] with i h1 h2 using h1 h2
  have bMinus : Y0 < 0 → ∀ᶠ i in l, m i ≤ ENNReal.ofReal ((max (-G) 0 + η) * δ i) := by
    intro hY0
    have hT : Tendsto (fun i => Y i + tanH (δ i)) l (𝓝 (Y0 + 0)) := hY.add (tendsto_tanH hδ)
    rw [add_zero] at hT
    have hev : ∀ᶠ i in l, Y i + tanH (δ i) ≤ 0 :=
      (hT.eventually (gt_mem_nhds hY0)).mono fun i h => h.le
    have h1 := (tendsto_max0_div hδ hlp).add he
    rw [add_zero, max_comm] at h1
    refine eventually_ofReal (B := fun i =>
      max 0 ((1 - cos (δ i) - sin (δ i) * Xr i) / sin (θ + δ i)) + ε i * δ i)
      hδ (h1.congr' ?_) ?_ hη
    · filter_upwards [hpos] with i hi
      rw [add_div]
    · filter_upwards [hminus, hev] with i h1 h2 using h1 h2
  have bPlus : 0 < Y0 → ∀ᶠ i in l, m i ≤ ENNReal.ofReal ((lawPlus G + η) * δ i) := by
    intro hY0
    have hT : Tendsto (fun i => Y i + tanH (δ i)) l (𝓝 (Y0 + 0)) := hY.add (tendsto_tanH hδ)
    rw [add_zero] at hT
    have hlp0 : Tendsto (fun i => (1 - cos (δ i) - sin (δ i) * Xr i) / sin (θ + δ i)) l
        (𝓝 0) := by
      have := hlp.mul (tendsto_zero_of_right hδ)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [hpos] with i hi
      field_simp
    have hev : ∀ᶠ i in l, (1 - cos (δ i) - sin (δ i) * Xr i) / sin (θ + δ i) ≤
        Y i + tanH (δ i) := by
      have h1 := hlp0.eventually (gt_mem_nhds (half_pos hY0))
      have h2 := hT.eventually (lt_mem_nhds (half_lt_self hY0))
      filter_upwards [h1, h2] with i h1 h2 using by linarith
    have h1 := tendsto_nb2_div hδ (tendsto_max0_div hδ hlm) he
    have e : max (max 0 G) ((max 0 G + 1) / 2) = lawPlus G := by
      rw [lawPlus, max_comm 0 G, add_comm]
    rw [e] at h1
    refine eventually_ofReal hδ h1 ?_ hη
    filter_upwards [hplus, hev] with i h1 h2 using h1 h2
  -- Combine them.
  have hY0 : (Y0 / sin θ < 0 → Y0 < 0) ∧ (0 < Y0 / sin θ → 0 < Y0) :=
    ⟨fun h => by
      by_contra h'; push Not at h'; exact absurd h (not_lt.2 (div_nonneg h' hθ.le)),
     fun h => by
      by_contra h'; push Not at h'; exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h' hθ.le))⟩
  unfold lawRaw
  by_cases hq0 : q0 < 0
  · rw [if_pos hq0]; exact bLow hq0
  rw [if_neg hq0]
  have b2 : ∀ᶠ i in l, m i ≤ ENNReal.ofReal
      (((if Y0 / sin θ < 0 then max (-G) 0 else lawAbs G) + η) * δ i) := by
    split_ifs with h
    · exact bMinus (hY0.1 h)
    · exact bA
  have b3 : ∀ᶠ i in l, m i ≤ ENNReal.ofReal
      (((if 0 < Y0 / sin θ then lawPlus G else lawAbs G) + η) * δ i) := by
    split_ifs with h
    · exact bPlus (hY0.2 h)
    · exact bA
  rcases min_choice (if Y0 / sin θ < 0 then max (-G) 0 else lawAbs G)
      (if 0 < Y0 / sin θ then lawPlus G else lawAbs G) with h | h <;> rw [h] <;>
    rcases min_choice (lawAbs G) _ with h' | h' <;> rw [h'] <;> assumption

end Pointwise

end AngledSofa.Obtuse.PatternI.C2076.E2023
