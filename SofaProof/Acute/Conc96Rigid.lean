import SofaProof.Acute.Conc96Quad
import SofaProof.Acute.Eq12Five
import SofaProof.Acute.Thm1041Max
import SofaProof.Acute.Triples
import SofaProof.Acute.FiveInjCond
import SofaProof.Acute.FiveTailsProof

/-!
# Theorem 9.6.2 at the equality of Proposition 12.4.1 (`Acute.Thm962Rigid`)

Let `G = G_θ` be the five-phase cap and `K` a cap with `(K, B_K, D_K) ∈ L_θ` and
`Q_θ(x_K) = Q_θ(x_G)`. Along the segment from `x_G` to `x_K`,

  `−d²Q_θ/dλ² = 2(M − Q_θ(x_G) − Q_θ(x_K)) = 2(M − 2Q_θ(x_G)) = 2 DQ_θ(x_G; x_K) ≤ 0`

by Proposition 9.6.5 (`Qmix_sub_two_mul_Qθ`, at the joins of `G`) and Corollary 9.6.6
(`firstVarθ_nonpos`, with the contact balance of `G`). Theorem 9.6.2 writes the left side as
the sum of squares (9.4) (`two_mul_Qmix_sub`, `Sq.sosS_eq`), so it vanishes, and with it every
square of (9.4) at the split `m = φ` (`Sq.sosS_eq_zero`). This is `CoreSquaresVanish` with
`m = φ`, once the a.e. derivatives of the support differences are written as differences of
derivatives.
-/

noncomputable section

namespace AngledSofa.Acute.Conc96

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ φ : ℝ} {A A' K B D K' B' D' : Set ℝ²}

/-- The support differences of two triples are Lipschitz and satisfy the end conditions (9.3). -/
theorem triples_sos_data (hP : InTriples θ φ K B D) (hP' : InTriples θ φ K' B' D') :
    ∃ Lx Ly Lp Lr : NNReal, LipschitzWith Lx (fun t => dS K K' (al θ t)) ∧
      LipschitzWith Ly (fun t => dS K K' (be t)) ∧
      LipschitzWith Lp (fun t => dS B B' (al θ t + π)) ∧
      LipschitzWith Lr (fun t => dS D D' (be t + π)) ∧
      dS K K' (al θ θ) = 0 ∧ dS K K' (be 0) = 0 ∧ dS B B' (al θ θ + π) = 0 ∧
      dS B B' (al θ φ + π) = -dS K K' (al θ φ) ∧ dS D D' (be 0 + π) = 0 ∧
      dS D D' (be (θ - φ) + π) = -dS K K' (be (θ - φ)) := by
  have hKcap := hP.injCap.isCap
  have hK'cap := hP'.injCap.isCap
  obtain ⟨Lx, hx⟩ := lipschitz_dS_add hKcap.isCompact hKcap.nonempty hK'cap.isCompact
    hK'cap.nonempty (π / 2 - θ)
  obtain ⟨Ly, hy⟩ := lipschitz_dS_add hKcap.isCompact hKcap.nonempty hK'cap.isCompact
    hK'cap.nonempty (π / 2)
  obtain ⟨Lp, hp⟩ := lipschitz_dS_add hP.body_B.isCompact hP.body_B.nonempty
    hP'.body_B.isCompact hP'.body_B.nonempty (π / 2 - θ + π)
  obtain ⟨Lr, hr⟩ := lipschitz_dS_add hP.body_D.isCompact hP.body_D.nonempty
    hP'.body_D.isCompact hP'.body_D.nonempty (π / 2 + π)
  have ep : (fun t => dS B B' (t + (π / 2 - θ + π))) = fun t => dS B B' (al θ t + π) :=
    funext fun t => by simp only [al]; ring_nf
  have er : (fun t => dS D D' (t + (π / 2 + π))) = fun t => dS D D' (be t + π) :=
    funext fun t => by simp only [be]; ring_nf
  rw [ep] at hp
  rw [er] at hr
  refine ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr, ?_, ?_, ?_, triples_dS_B hP hP', ?_,
    triples_dS_D hP hP'⟩
  · simp only [al_self, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [be_zero, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [al_self, show π / 2 + π = 3 * π / 2 by ring, dS, triples_B_floor hP,
      triples_B_floor hP', sub_self]
  · simp only [be_zero, show π / 2 + π = 3 * π / 2 by ring, dS, triples_D_floor hP,
      triples_D_floor hP', sub_self]


theorem ae_deriv_dS_al (hA : IsCompact A) (hAne : A.Nonempty) (hA' : IsCompact A')
    (hA'ne : A'.Nonempty) (θ : ℝ) :
    ∀ᵐ t, deriv (fun t => dS A A' (al θ t)) t = deriv (suppA θ A') t - deriv (suppA θ A) t := by
  filter_upwards [(countable_excAt_add hA hAne hA' hA'ne (π / 2 - θ)).ae_notMem volume] with t ht
  obtain ⟨h0, h0'⟩ := notMem_excAt (A := A) (A' := A') (ψ := t + (π / 2 - θ)) ht
  have d : HasDerivAt (suppA θ A) (edgeMax A (al θ t)) t :=
    HasDerivAt.comp_add_const t (π / 2 - θ) (hasDerivAt_supportFn_of_edgeLength_eq_zero hA hAne h0)
  have d' : HasDerivAt (suppA θ A') (edgeMax A' (al θ t)) t :=
    HasDerivAt.comp_add_const t (π / 2 - θ)
      (hasDerivAt_supportFn_of_edgeLength_eq_zero hA' hA'ne h0')
  have dd : HasDerivAt (fun t => dS A A' (al θ t)) (edgeMax A' (al θ t) - edgeMax A (al θ t)) t :=
    d'.sub d
  rw [dd.deriv, d.deriv, d'.deriv]

theorem ae_deriv_dS_be (hA : IsCompact A) (hAne : A.Nonempty) (hA' : IsCompact A')
    (hA'ne : A'.Nonempty) :
    ∀ᵐ t, deriv (fun t => dS A A' (be t)) t = deriv (suppB A') t - deriv (suppB A) t := by
  filter_upwards [(countable_excAt_add hA hAne hA' hA'ne (π / 2)).ae_notMem volume] with t ht
  obtain ⟨h0, h0'⟩ := notMem_excAt (A := A) (A' := A') (ψ := t + π / 2) ht
  have d : HasDerivAt (suppB A) (edgeMax A (be t)) t :=
    HasDerivAt.comp_add_const t (π / 2) (hasDerivAt_supportFn_of_edgeLength_eq_zero hA hAne h0)
  have d' : HasDerivAt (suppB A') (edgeMax A' (be t)) t :=
    HasDerivAt.comp_add_const t (π / 2) (hasDerivAt_supportFn_of_edgeLength_eq_zero hA' hA'ne h0')
  have dd : HasDerivAt (fun t => dS A A' (be t)) (edgeMax A' (be t) - edgeMax A (be t)) t :=
    d'.sub d
  rw [dd.deriv, d.deriv, d'.deriv]

/-- **Theorem 9.6.2 at the equality of Proposition 12.4.1** (`Acute.Thm962Rigid`), with the
split `m = φ`. -/
theorem thm962Rigid : Thm962Rigid := by
  intro θ hθ h1 φ ψ lam hs K hK _ hQ
  set G := fiveCap θ φ ψ lam with hGdef
  have hpi := pi_pos
  have hθ0 : 0 < θ := φStar_pos'.trans hθ
  have hφ0 : 0 < φ := hs.1
  have hφθ : φ < θ / 2 := by linarith [hs.2.1, hs.2.2.1]
  have hG := fiveCap_inTriples thm947 fiveInjCap hθ h1 hs
  have hC := fiveContactBalance θ hθ h1 φ ψ lam hs
  have e1 := Qmix_sub_two_mul_Qθ hθ0 h1 hφ0 hφθ hG hC.joinB hC.joinD hK
  have e2 := BalCrit.firstVarθ_nonpos hθ0 h1 hφ0 hφθ hG hC hK
  have e3 := two_mul_Qmix_sub hθ0 h1 hφ0 hφθ hG hK
  have e4 := triples_sosS_nonneg hθ0 h1 hφ0 hφθ hG hK
  have hzero : Sq.sosS θ φ (fun t => dS G K (al θ t)) (fun t => dS G K (be t))
      (fun t => dS (Bcut θ φ G) (Bcut θ φ K) (al θ t + π))
      (fun t => dS (Dcut θ φ G) (Dcut θ φ K) (be t + π)) = 0 := by
    linarith
  obtain ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr, c1, c2, c3, c4, c5, c6⟩ := triples_sos_data hG hK
  obtain ⟨s1, s2, s3, s4, s5⟩ :=
    Sq.sosS_eq_zero θ φ _ _ _ _ hθ0 h1 hφ0 hφθ hx hy hp hr c1 c2 c3 c4 c5 c6 hzero
  have hGcap := hG.injCap.isCap
  have hKcap := hK.injCap.isCap
  have dx := ae_deriv_dS_al hGcap.isCompact hGcap.nonempty hKcap.isCompact hKcap.nonempty θ
  have dy := ae_deriv_dS_be hGcap.isCompact hGcap.nonempty hKcap.isCompact hKcap.nonempty
  refine ⟨φ, ⟨le_rfl, by linarith⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (lt_irrefl _)
  · filter_upwards [s2, dy] with t h hd ht
    have := h ht
    rw [hd] at this
    exact this
  · filter_upwards [s1, dx] with t h hd ht
    have ht' : t ∈ Ioo 0 θ := by
      rcases ht with ht | ht
      · exact ⟨ht.1, ht.2.trans (by linarith)⟩
      · exact ⟨hφ0.trans ht.1, ht.2⟩
    have := h ht'
    rw [hd] at this
    exact this
  · filter_upwards [s3, s4, dy] with t h3 h4 hd ht
    have : deriv (fun t => dS G K (be t)) t - dS G K (be t) * Sq.gL 0 t = 0 := by
      rcases ht with ht | ht
      · exact h3 ht
      · exact h4 ht
    rw [hd] at this
    simp only [Sq.gL, sub_zero] at this
    exact this
  · exact s5

end AngledSofa.Acute.Conc96
