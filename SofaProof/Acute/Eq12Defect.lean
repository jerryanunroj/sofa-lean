import SofaProof.Acute.Uniq2Side

/-!
# Penalized selection and total defect (Lemma 12.2.3, Proposition 12.2.4)

The named input `Thm1231Defect` of Theorem 12.3.1 (every maximizing ω-cap is a defect limit) is
split here into its two steps in Section 12.2:

* `penaltyθ`: the penalty (12.1), `P_n(K) = δ_n ∑_{t ∈ Θ_n} ∑_{ξ ∈ {α, β}} (h_K(ξ(t)) − h_{K*}(ξ(t)))²`;
* `IsPenalMaxθ`: `K` maximizes `A_n − P_n` among the polygon caps on `Θ_n` contained in the
  box `B`;
* `Lemma1223`: **Lemma 12.2.3** (penalized selection): for a maximizer `K*` there is a compact
  box `B` with `K* ⊆ int B` (the box contains `C_4 ⊇ K*` in its interior) in which the
  penalized maximizers exist on every dyadic mesh `Θ_{2^{k+2}}` (`n ≥ 4`), and every choice of
  them converges to `K*`;
* `Prop1224`: **Proposition 12.2.4** (total defect): for such a choice,
  `E_{Θ_n}(K_n) ≤ C η_n` for large `n`, with `η_n = d_H(K_n, K*)`;
* `thm1231Defect_of : Lemma1223 → Prop1224 → Thm1231Defect`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- **The penalty (12.1)** on the mesh `Θ_n`, `δ_n = ω/n`:
`P_n(K) = δ_n ∑_{t ∈ Θ_n} ((h_K(α(t)) − h_{K*}(α(t)))² + (h_K(β(t)) − h_{K*}(β(t)))²)`. -/
def penaltyθ (θ ω : ℝ) (n : ℕ) (Kstar K : Set ℝ²) : ℝ :=
  ω / n * ∑ t ∈ uniformAngles ω n,
    ((supportFn K (al θ t) - supportFn Kstar (al θ t)) ^ 2 +
      (supportFn K (be t) - supportFn Kstar (be t)) ^ 2)

/-- A **penalized maximizer** (Lemma 12.2.3): a polygon cap `K ⊆ B` on the mesh `Θ_n` that
maximizes `A_n − P_n = A_{Θ_n} − P_n` among the polygon caps on `Θ_n` contained in `B`. -/
def IsPenalMaxθ (θ ω : ℝ) (n : ℕ) (Kstar B K : Set ℝ²) : Prop :=
  IsPolyCapθ θ ω (uniformAngles ω n) K ∧ K ⊆ B ∧
    ∀ K', IsPolyCapθ θ ω (uniformAngles ω n) K' → K' ⊆ B →
      polyAreaθ θ ω (uniformAngles ω n) K' - penaltyθ θ ω n Kstar K' ≤
        polyAreaθ θ ω (uniformAngles ω n) K - penaltyθ θ ω n Kstar K

/-- **Lemma 12.2.3** (penalized selection), for `0 < ω ≤ θ ≤ π/2` and a maximizer `K*`: there is
a compact box `B` with `K* ⊆ int B` such that `A_n − P_n` attains its maximum among the polygon
caps in `B` on every dyadic mesh `Θ_n`, `n = 2^{k+2} ≥ 4`, and every choice of maximizers
converges to `K*` in the Hausdorff distance. (The paper also records `A_n(K_n) − P_n(K_n) ≥ µ_ω`
and `P_n(K_n) → 0`; they are not needed downstream.) -/
def Lemma1223 : Prop :=
  ∀ θ ω (Kstar : Set ℝ²), Setup θ ω → IsMaxCapθ θ ω Kstar →
    ∃ B : Set ℝ², IsCompact B ∧ Kstar ⊆ interior B ∧
      (∀ k : ℕ, ∃ K, IsPenalMaxθ θ ω (2 ^ (k + 2)) Kstar B K) ∧
      ∀ Ks : ℕ → Set ℝ², (∀ k, IsPenalMaxθ θ ω (2 ^ (k + 2)) Kstar B (Ks k)) →
        Tendsto (fun k => Metric.hausdorffDist (Ks k) Kstar) atTop (𝓝 0)

/-- **Proposition 12.2.4** (total defect), for `0 < ω ≤ θ ≤ π/2`, a maximizer `K*`, and a box
`B` as in Lemma 12.2.3: if penalized maximizers `K_n` in `B` converge to `K*`, then
`E_{Θ_n}(K_n) ≤ C_{θ,ω,B} η_n` for all sufficiently large `n`, `η_n = d_H(K_n, K*)`. -/
def Prop1224 : Prop :=
  ∀ θ ω (Kstar B : Set ℝ²), Setup θ ω → IsMaxCapθ θ ω Kstar → IsCompact B →
    Kstar ⊆ interior B →
    ∀ Ks : ℕ → Set ℝ², (∀ k, IsPenalMaxθ θ ω (2 ^ (k + 2)) Kstar B (Ks k)) →
      Tendsto (fun k => Metric.hausdorffDist (Ks k) Kstar) atTop (𝓝 0) →
      ∃ C : ℝ, ∀ᶠ k in atTop,
        totalDefectθ θ ω (uniformAngles ω (2 ^ (k + 2))) (Ks k) ≤
          C * Metric.hausdorffDist (Ks k) Kstar

/-- **Lemma 12.2.3 and Proposition 12.2.4** give `Thm1231Defect`: every maximizing ω-cap is the
Hausdorff limit of polygon caps on refining dyadic meshes with total positive defect tending to
zero. -/
theorem thm1231Defect_of (h1 : Lemma1223) (h2 : Prop1224) : Thm1231Defect := by
  intro θ ω K hs hmax
  obtain ⟨B, hB, hint, hex, hconv⟩ := h1 θ ω K hs hmax
  choose Ks hKs using hex
  have hlim := hconv Ks hKs
  obtain ⟨C, hC⟩ := h2 θ ω K B hs hmax hB hint Ks hKs hlim
  refine ⟨hmax.1, fun i => 2 ^ (i + 2), Ks, ?_, fun i => ⟨?_, i + 2, rfl⟩,
    fun i => (hKs i).1, hlim, ?_⟩
  · exact fun i j hij => Nat.pow_lt_pow_right (by norm_num) (by omega)
  · exact Nat.one_lt_two_pow (by omega)
  · have hup : Tendsto (fun k => C * Metric.hausdorffDist (Ks k) K) atTop (𝓝 0) := by
      simpa using hlim.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun k => Finset.sum_nonneg fun _ _ => le_max_right _ _) hC

end AngledSofa.Acute
