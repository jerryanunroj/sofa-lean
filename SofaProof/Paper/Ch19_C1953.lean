import SofaProof.Obtuse.PatternI.S1959Cor1953
import SofaProof.Obtuse.PatternI.S1959Lem1954

/-!
# Corollary 19.5.3 (`q₂ ≤ 1`), as printed

"For `π/2 < θ ≤ θc`, every cap with `q₂ ≤ 1` on `[θ − π/2, π/2]` has `q₂ ≤ 1` throughout
`[0, θ]`. […] In particular the top edge of a structured maximizer misses the niche, since
`N(K) ⊂ {p₂ < 1}`."

The repository's `Cor1953` (`S1959Defs.lean`) also assumes that the cap is grounded; that
hypothesis is not used by its proof (`cor1953_of`, `S1959Cor1953.lean`). Here:

* `Cor1953R θ`: the printed statement, for every cap (no groundedness);
* `cor1953R_of`: it holds under `π/2 < θ < π` and `2/3 < sin θ` (the proof of `cor1953_of`,
  i.e. the top-line argument of Proposition 19.1.2, without the unused hypothesis);
* `cor1953R`: **Corollary 19.5.3** for `π/2 < θ ≤ θc`;
* `cor1953R_top`: the "in particular": for a structured maximizer the top edge
  `e_K(π/2) = K ∩ {p₂ = 1}` is disjoint from `N(K)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse C2071
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- **Corollary 19.5.3** (`q₂ ≤ 1`), as printed: every cap with `q₂ ≤ 1` on
`[θ − π/2, π/2]` has `q₂ ≤ 1` on `[0, θ]`. -/
def Cor1953R (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsCapI θ K →
    (∀ t ∈ Icc (θ - π / 2) (π / 2), cornerH θ K t ≤ 1) → ∀ t ∈ Icc 0 θ, cornerH θ K t ≤ 1

/-- **Corollary 19.5.3** under `2/3 < sin θ` (which gives `s² + s > 1`), for every cap. -/
theorem cor1953R_of (h0 : π / 2 < θ) (hθπ : θ < π) (hs2 : 2 / 3 < sin θ) : Cor1953R θ := by
  intro K hcap hmid' t ht
  have hs : 0 < sin θ := by linarith
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
    linarith
  have hmid : ∀ x, θ - π / 2 ≤ x → x ≤ π / 2 → cornerH θ K x ≤ 1 := fun x h1 h2 =>
    hmid' x ⟨h1, h2⟩
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst ht0
    have e := cornerH_mul_sin hs.ne' hc K 0
    have hb : be 0 = π / 2 := by simp [be]
    rw [hb, hcap.supp_top, sin_zero] at e
    have : cornerH θ K 0 = 0 := by
      have : cornerH θ K 0 * sin θ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hs.ne'
    linarith
  rcases ht.2.eq_or_lt with htθ | htθ
  · subst htθ
    have e := cornerH_mul_sin hs.ne' hc K t
    have ha : al t t = π / 2 := by simp [al]
    rw [ha, hcap.supp_top] at e
    simp only [sub_self, sin_zero, zero_mul, mul_zero, add_zero] at e
    have : cornerH t K t = 0 := by
      have : cornerH t K t * sin t = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hs.ne'
    linarith
  have hsp : ∀ x, 0 < x → x < θ → 0 < sin x ∧ 0 < sin (θ - x) := fun x h1 h2 =>
    ⟨sin_pos_of_pos_of_lt_pi h1 (by linarith), sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith)⟩
  obtain ⟨hst, hsT⟩ := hsp t ht0 htθ
  rw [cornerH_le_one_iff hs hc K hst hsT]
  obtain ⟨c, k, k', hk, hk', hDt, hle⟩ :=
    exists_H hcap.isCompact hcap.nonempty hcap.subset t hst.ne' hsT.ne'
  rcases lt_or_ge t (θ - π / 2) with hl | hl
  · have hm := Hfun_mono_left hθπ hs2 hk hk' ht0 hl.le le_rfl
    obtain ⟨h1, h2⟩ := hsp (θ - π / 2) (by linarith) (by linarith [pi_pos])
    have hD2 := hle _ h1 h2
    have hq2 := (cornerH_le_one_iff hs hc K h1 h2).1 (hmid _ le_rfl (by linarith))
    linarith
  rcases le_or_gt t (π / 2) with hr | hr
  · exact (cornerH_le_one_iff hs hc K hst hsT).1 (hmid t hl hr)
  · have hm := Hfun_anti_right hθπ hs2 hk hk' le_rfl hr.le htθ
    obtain ⟨h1, h2⟩ := hsp (π / 2) (by linarith [pi_pos]) h0
    have hD2 := hle _ h1 h2
    have hq2 := (cornerH_le_one_iff hs hc K h1 h2).1 (hmid _ (by linarith) le_rfl)
    linarith

/-- **Corollary 19.5.3** for `π/2 < θ ≤ θc`, for every cap. -/
theorem cor1953R (h0 : π / 2 < θ) (hθc : θ ≤ θc) : Cor1953R θ :=
  cor1953R_of h0 (hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti))
    (two_thirds_lt_sin two_thirds_lt_sin_θc h0 hθc)

/-- `Cor1953R` contains the repository's statement `Cor1953` (which also assumes that the cap
is grounded). -/
theorem cor1953_of_cor1953R (h : Cor1953R θ) : Cor1953 θ := fun K hK _ hmid => h K hK hmid

/-- **Corollary 19.5.3**, "in particular": for `π/2 < θ ≤ θc`, the top edge
`e_K(π/2) = K ∩ {p₂ = 1}` of a structured maximizer misses the niche, since `q₂ ≤ 1` on
`[0, θ]` gives `N(K) ⊂ {p₂ < 1}`. -/
theorem cor1953R_top (h0 : π / 2 < θ) (hθc : θ ≤ θc) {K : Set ℝ²} (hK : IsStructuredMax θ K) :
    Disjoint (edge K (π / 2)) (nicheI θ K) := by
  have hθπ : θ < π := hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  have hcap := hK.regular.isCap
  have hq := cor1953R h0 hθc K hcap hK.top
  rw [Set.disjoint_left]
  intro z hz hzN
  have h1 : z 1 = 1 := by
    have e : ⟪z, u (π / 2)⟫ = supportFn K (π / 2) := hz.2
    rw [inner_u_decomp, cos_pi_div_two, sin_pi_div_two, hcap.supp_top] at e
    linarith
  have := niche_below_top h0 hθπ hq hzN
  linarith

end AngledSofa.Obtuse.PatternI
