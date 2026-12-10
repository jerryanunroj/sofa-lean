import SofaProof.Obtuse.PatternI.C2076Lem2061
import SofaProof.Paper.Ch21Lem2111

/-!
# Lemma 20.6.1 (two support estimates), with the strict sign in (b)

"(a) If `z ∈ e_K(α(t))`, `t < θ`, then `(r − z) · u_α(u) ≤ (r₂ − z₂) sin(u − t)/sin(θ − t)` for
all `r ∈ K`, `u ∈ [0, θ]`. Hence `A_z(u) ≥ 1 − z₂ sin(t − u)/sin(θ − t) > 0` for
`0 < u < t ≤ θ/2`. (b) If `z ∈ e_K(α(t))` and `u − t ≥ π − θ`, then `B_z(u) ≤ 1 − ℓ_bot s < 0`.
The mirror statements hold for the faces with normals `β(t)`."

The repository's `Lem2061` (`lem2061`) states (b) as `B_z(u) ≤ 1 − ℓ_bot s` for every grounded
cap. The strict sign `1 − ℓ_bot s < 0` is `ℓ_bot > 1/s`, which holds under the standing
hypotheses of Section 20.6 (`K` a grounded cap with `A(K) = µ*_I`) by Proposition 20.5.2
(`Ch21.prop2052`). Here:

* `lem2061_strict_of_floor`: Lemma 20.6.1 with the strict sign, for a grounded cap with
  `ℓ_bot > 1/s`;
* `lem2061_strict`: Lemma 20.6.1 as printed, for a grounded cap with `A(K) = µ*_I`
  (`π/2 < θ ≤ θc`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-- The conclusion of **Lemma 20.6.1** with the strict sign in (b). -/
def Lem2061Concl (θ : ℝ) (K : Set ℝ²) : Prop :=
  (∀ t ∈ Ico 0 θ, ∀ z ∈ edge K (al θ t),
      (∀ r ∈ K, ∀ w ∈ Icc 0 θ, ⟪r - z, u (al θ w)⟫ ≤ (r 1 - z 1) * sin (w - t) / sin (θ - t)) ∧
      ∀ w : ℝ, 0 < w → w < t → t ≤ θ / 2 →
        1 - z 1 * sin (t - w) / sin (θ - t) ≤ Aval θ K z w ∧
          0 < 1 - z 1 * sin (t - w) / sin (θ - t)) ∧
    (∀ t ∈ Ioc 0 θ, ∀ z ∈ edge K (be t),
      (∀ r ∈ K, ∀ w ∈ Icc 0 θ, ⟪r - z, u (be w)⟫ ≤ (r 1 - z 1) * sin (t - w) / sin t) ∧
      ∀ w : ℝ, w < θ → t < w → θ / 2 ≤ t →
        1 - z 1 * sin (w - t) / sin t ≤ Bval K z w ∧ 0 < 1 - z 1 * sin (w - t) / sin t) ∧
    (∀ t ∈ Icc 0 θ, ∀ z ∈ edge K (al θ t), ∀ w ∈ Icc 0 θ, π - θ ≤ w - t →
      Bval K z w ≤ 1 - floorLen K * sin θ ∧ 1 - floorLen K * sin θ < 0) ∧
    (∀ t ∈ Icc 0 θ, ∀ z ∈ edge K (be t), ∀ w ∈ Icc 0 θ, π - θ ≤ t - w →
      Aval θ K z w ≤ 1 - floorLen K * sin θ ∧ 1 - floorLen K * sin θ < 0)

/-- **Lemma 20.6.1** with the strict sign in (b), for a grounded cap with `ℓ_bot > 1/s`
(`π/2 < θ ≤ θc`). -/
theorem lem2061_strict_of_floor {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ θc) {K : Set ℝ²}
    (hK : IsCapI θ K) (hg : IsGrounded K) (hlen : 1 / sin θ < floorLen K) :
    Lem2061Concl θ K := by
  have hπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hneg : 1 - floorLen K * sin θ < 0 := by
    rw [div_lt_iff₀ hs] at hlen; linarith
  obtain ⟨ha, hb, hc, hd⟩ := lem2061 θ h0 h1 K hK hg
  exact ⟨ha, hb, fun t ht z hz w hw hwt => ⟨hc t ht z hz w hw hwt, hneg⟩,
    fun t ht z hz w hw hwt => ⟨hd t ht z hz w hw hwt, hneg⟩⟩

/-- **Lemma 20.6.1** (two support estimates), as printed, under the standing hypotheses of
Section 20.6: `π/2 < θ ≤ θc` and `K` a grounded cap with `A(K) = µ*_I`. The strict sign
`1 − ℓ_bot s < 0` is Proposition 20.5.2. -/
theorem lem2061_strict {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ θc) {K : Set ℝ²} (hK : IsCapI θ K)
    (hg : IsGrounded K) (harea : areaI θ K = muI θ) : Lem2061Concl θ K :=
  lem2061_strict_of_floor h0 h1 hK hg ((Ch21.prop2052 θ h0 h1).2.2 K hK hg harea).1

end AngledSofa.Obtuse.PatternI.C2076
