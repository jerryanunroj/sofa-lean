import SofaProof.Obtuse.PatternI.S1959Defs
import SofaProof.Obtuse.PatternI.C2071

/-!
# Corollary 19.5.3 (`q₂ ≤ 1`)

**Corollary 19.5.3**: for `π/2 < θ ≤ θc`, every cap with `q₂ ≤ 1` on `[θ − π/2, π/2]` has
`q₂ ≤ 1` on `[0, θ]`. The proof is the top-line argument of Proposition 19.1.2, which is
formalized in `C2071.lean` (the side ranges of Lemma 20.7.1); we reuse it with the middle
range as the hypothesis. `cor1953_of` needs only `2/3 < sin θ`; `cor1953` is the statement
for `π/2 < θ ≤ θc`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse C2071

variable {θ : ℝ}

/-- **Corollary 19.5.3** under `2/3 < sin θ` (which gives `s² + s > 1`). -/
theorem cor1953_of (h0 : π / 2 < θ) (hθπ : θ < π) (hs2 : 2 / 3 < sin θ) : Cor1953 θ := by
  intro K hcap _ hmid' t ht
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

/-- **Corollary 19.5.3** for `π/2 < θ ≤ θc`. -/
theorem cor1953 (h0 : π / 2 < θ) (hθc : θ ≤ θc) : Cor1953 θ :=
  cor1953_of h0 (hθc.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti))
    (two_thirds_lt_sin two_thirds_lt_sin_θc h0 hθc)

end AngledSofa.Obtuse.PatternI
