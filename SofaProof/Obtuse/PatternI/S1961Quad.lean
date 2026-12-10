import SofaProof.Obtuse.PatternI.S1961Gap
import SofaProof.Obtuse.PatternI.S1961Sq
import SofaProof.Acute.Conc96Quad

/-!
# Proposition 9.6.1 for the obtuse triples of Definition 19.2.1

Section 19.2: for `(K, B, D) ∈ L_θ(φ, χ)` the support data `a, b, ă, b̆` satisfy the end
conditions (9.3), "so the support formula of Proposition 9.6.1 applies, including the side
coefficient `½ cot θ = −|c|/(2s)`. In particular `Q_θ` is quadratic."

This file ports the polarized form of Proposition 9.6.1 (`Acute/Conc96Quad.lean`) to
`π/2 < θ < π` and the triples `InTriplesI θ φ (θ − φ)`, with `χ = θ − φ`:

* `volB_polarI`: the cap term, using the side gaps of a grounded obtuse cap
  (`capI_gapR`, `capI_gapL`);
* `tailB_polarI`, `tailD_polarI`: the tails;
* `two_mul_Qmix_subI`: `−d²Q_θ/dλ² = 2(M − Q_θ(P) − Q_θ(P*)) = sosS(x, y, ϖ, ϱ)`;
* `triplesI_sos_data`: the support differences are Lipschitz and satisfy (9.3) (= (19.8)).

`QθI θ φ (θ − φ)` is by definition `Acute.Qθ θ φ`, and the mixed form is `Conc96.Qmix θ φ`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Acute.Conc96
open scoped RealInnerProductSpace Interval

variable {θ φ : ℝ} {K B D K' B' D' : Set ℝ²}

theorem QθI_eq_Qθ (θ φ : ℝ) (K B D : Set ℝ²) : QθI θ φ (θ - φ) K B D = Qθ θ φ K B D := rfl

theorem capI_isConvexBody (hK : IsCapI θ K) : IsConvexBody K :=
  ⟨hK.convex, hK.isCompact, hK.nonempty⟩

/-! ## End conditions (19.8) -/

/-- The floor end of the tail `B`: `h_B(3π/2) = 0` (from the wall equality at `t = θ`). -/
theorem triplesI_B_floor {χ : ℝ} (hP : InTriplesI θ φ χ K B D) :
    supportFn B (3 * π / 2) = 0 := by
  have h := hP.wallB_right
  rw [al_self, hP.cap.supp_top, show π / 2 + π = 3 * π / 2 by ring] at h
  linarith

/-- The floor end of the tail `D`: `h_D(3π/2) = 0` (from the wall equality at `t = 0`). -/
theorem triplesI_D_floor {χ : ℝ} (hP : InTriplesI θ φ χ K B D) :
    supportFn D (3 * π / 2) = 0 := by
  have h := hP.wallD_left
  rw [be_zero, hP.cap.supp_top, show π / 2 + π = 3 * π / 2 by ring] at h
  linarith

theorem triplesI_dS_B {χ : ℝ} (hP : InTriplesI θ φ χ K B D)
    (hP' : InTriplesI θ φ χ K' B' D') : dS B B' (al θ φ + π) = -dS K K' (al θ φ) := by
  have h1 := hP.wallB_left
  have h2 := hP'.wallB_left
  unfold dS; linarith

theorem triplesI_dS_D {χ : ℝ} (hP : InTriplesI θ φ χ K B D)
    (hP' : InTriplesI θ φ χ K' B' D') : dS D D' (be χ + π) = -dS K K' (be χ) := by
  have h1 := hP.wallD_right
  have h2 := hP'.wallD_right
  unfold dS; linarith

/-- The support differences `x = δa`, `y = δb`, `ϖ = δă`, `ϱ = δb̆` of two triples are
Lipschitz and satisfy the end conditions (19.8) = (9.3). -/
theorem triplesI_sos_data (hP : InTriplesI θ φ (θ - φ) K B D)
    (hP' : InTriplesI θ φ (θ - φ) K' B' D') :
    ∃ Lx Ly Lp Lr : NNReal, LipschitzWith Lx (fun t => dS K K' (al θ t)) ∧
      LipschitzWith Ly (fun t => dS K K' (be t)) ∧
      LipschitzWith Lp (fun t => dS B B' (al θ t + π)) ∧
      LipschitzWith Lr (fun t => dS D D' (be t + π)) ∧
      dS K K' (al θ θ) = 0 ∧ dS K K' (be 0) = 0 ∧ dS B B' (al θ θ + π) = 0 ∧
      dS B B' (al θ φ + π) = -dS K K' (al θ φ) ∧ dS D D' (be 0 + π) = 0 ∧
      dS D D' (be (θ - φ) + π) = -dS K K' (be (θ - φ)) := by
  have hKcap := hP.cap
  have hK'cap := hP'.cap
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
  refine ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr, ?_, ?_, ?_, triplesI_dS_B hP hP', ?_,
    triplesI_dS_D hP hP'⟩
  · simp only [al_self, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [be_zero, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [al_self, show π / 2 + π = 3 * π / 2 by ring, dS, triplesI_B_floor hP,
      triplesI_B_floor hP', sub_self]
  · simp only [be_zero, show π / 2 + π = 3 * π / 2 by ring, dS, triplesI_D_floor hP,
      triplesI_D_floor hP', sub_self]

/-! ## The cap term -/

/-- **The cap term** for grounded obtuse caps (Lemma 8.3.2 in polarized form, with the side
gaps): `2V(K, K*) − |K|₂ − |K*|₂ = ∫₀^θ (E(x) + E(y)) − cot θ (x(0)² + y(θ)²)`. -/
theorem volB_polarI (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : IsCapI θ K) (hg : IsGrounded K)
    (hK' : IsCapI θ K') (hg' : IsGrounded K') :
    2 * volB K K' - volB K K - volB K' K' =
      (∫ t in (0:ℝ)..θ, (deriv (fun t => dS K K' (al θ t)) t ^ 2 - dS K K' (al θ t) ^ 2)) +
        (∫ t in (0:ℝ)..θ, (deriv (fun t => dS K K' (be t)) t ^ 2 - dS K K' (be t) ^ 2)) -
        cos θ / sin θ * (dS K K' (al θ 0) ^ 2 + dS K K' (be θ) ^ 2) := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  have hK'c := hK'.isCompact
  have hK'ne := hK'.nonempty
  obtain ⟨L, hL⟩ := lipschitz_dS hKc hKne hK'c hK'ne
  have iE := Conc96.Sq.intervalIntegrable_E hL
  unfold volB
  rw [integral_polar hKc hKne hK'c hK'ne, show -(π / 2) + 2 * π = 3 * π / 2 by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iE _ (al θ 0)) (iE (al θ 0) _),
    ← intervalIntegral.integral_add_adjacent_intervals (iE (al θ 0) (π / 2)) (iE (π / 2) _),
    ← intervalIntegral.integral_add_adjacent_intervals (iE (π / 2) (be θ)) (iE (be θ) _)]
  obtain ⟨X, hX⟩ := capI_gapR hθ1 hθ2 hK hg
  obtain ⟨X', hX'⟩ := capI_gapR hθ1 hθ2 hK' hg'
  obtain ⟨Y, hY⟩ := capI_gapL hθ1 hθ2 hK hg
  obtain ⟨Y', hY'⟩ := capI_gapL hθ1 hθ2 hK' hg'
  have hal : -(π / 2) ≤ al θ 0 := by simp only [al]; linarith
  have hbe : be θ ≤ 3 * π / 2 := by simp only [be]; linarith
  have g1 := integral_E_cos (g := dS K K') (X := X' - X) hal fun ψ hψ => by
    rw [dS, hX ψ hψ, hX' ψ hψ]; ring
  have g2 := integral_E_cos (g := dS K K') (X := Y' - Y) hbe fun ψ hψ => by
    rw [dS, hY ψ hψ, hY' ψ hψ]; ring
  have x0 : dS K K' (al θ 0) = (X' - X) * sin θ := by
    rw [dS, hX _ ⟨hal, le_rfl⟩, hX' _ ⟨hal, le_rfl⟩]
    simp only [al, zero_add, cos_pi_div_two_sub]; ring
  have yθ : dS K K' (be θ) = -((Y' - Y) * sin θ) := by
    rw [dS, hY _ ⟨le_rfl, hbe⟩, hY' _ ⟨le_rfl, hbe⟩]
    simp only [be, cos_add_pi_div_two]; ring
  have a1 := integral_E_shift' (dS K K') (fun t => dS K K' (al θ t)) (al θ 0) (π / 2)
    (π / 2 - θ) fun t => rfl
  have a2 := integral_E_shift' (dS K K') (fun t => dS K K' (be t)) (π / 2) (be θ)
    (π / 2) fun t => rfl
  rw [show al θ 0 - (π / 2 - θ) = 0 by simp only [al]; ring,
    show π / 2 - (π / 2 - θ) = θ by ring] at a1
  rw [show π / 2 - π / 2 = (0:ℝ) by ring, show be θ - π / 2 = θ by simp only [be]; ring] at a2
  rw [g1, g2, a1, a2, x0, yθ]
  have e1 : sin (al θ 0) = cos θ := by simp only [al, zero_add, sin_pi_div_two_sub]
  have e2 : cos (al θ 0) = sin θ := by simp only [al, zero_add, cos_pi_div_two_sub]
  have e3 : sin (be θ) = cos θ := by simp only [be, sin_add_pi_div_two]
  have e4 : cos (be θ) = -sin θ := by simp only [be, cos_add_pi_div_two]
  have e5 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  rw [e1, e2, e3, e4, e5, sin_neg, cos_neg, cos_pi_div_two]
  field_simp
  ring

/-! ## The tails -/

/-- **The tail `B`** (Theorem 9.3.1 in polarized form, with the floor end). -/
theorem tailB_polarI {χ : ℝ} (hφθ : φ < θ)
    (hP : InTriplesI θ φ χ K B D) (hP' : InTriplesI θ φ χ K' B' D') :
    2 * (Sofa.convB (al θ φ + π) (3 * π / 2) B B' + Sofa.convB (al θ φ + π) (3 * π / 2) B' B -
        Sofa.convB (al θ φ + π) (3 * π / 2) B B - Sofa.convB (al θ φ + π) (3 * π / 2) B' B') =
      dS B B' (al θ φ + π) * dE B B' (al θ φ + π) +
        ∫ t in φ..θ, (deriv (fun t => dS B B' (al θ t + π)) t ^ 2 - dS B B' (al θ t + π) ^ 2) := by
  have hpi := pi_pos
  have hab : al θ φ + π < 3 * π / 2 := by simp only [al]; linarith
  rw [convB_polar hP.body_B.isCompact hP.body_B.nonempty hP'.body_B.isCompact
    hP'.body_B.nonempty hab]
  have h0 : dS B B' (3 * π / 2) = 0 := by
    rw [dS, triplesI_B_floor hP, triplesI_B_floor hP', sub_self]
  have a1 := integral_E_shift' (dS B B') (fun t => dS B B' (al θ t + π)) (al θ φ + π) (3 * π / 2)
    (π / 2 - θ + π) fun t => by simp only [al]; ring_nf
  rw [show al θ φ + π - (π / 2 - θ + π) = φ by simp only [al]; ring,
    show 3 * π / 2 - (π / 2 - θ + π) = θ by ring] at a1
  rw [h0, a1]
  ring

/-- **The tail `D`** (Theorem 9.3.1 in polarized form, with the floor end). -/
theorem tailD_polarI {χ : ℝ} (hχ : 0 < χ)
    (hP : InTriplesI θ φ χ K B D) (hP' : InTriplesI θ φ χ K' B' D') :
    2 * (Sofa.convB (3 * π / 2) (be χ + π) D D' +
        Sofa.convB (3 * π / 2) (be χ + π) D' D -
        Sofa.convB (3 * π / 2) (be χ + π) D D -
        Sofa.convB (3 * π / 2) (be χ + π) D' D') =
      -(dS D D' (be χ + π) * dM D D' (be χ + π)) +
        ∫ t in (0:ℝ)..χ, (deriv (fun t => dS D D' (be t + π)) t ^ 2 -
          dS D D' (be t + π) ^ 2) := by
  have hpi := pi_pos
  have hab : 3 * π / 2 < be χ + π := by simp only [be]; linarith
  rw [convB_polar hP.body_D.isCompact hP.body_D.nonempty hP'.body_D.isCompact
    hP'.body_D.nonempty hab]
  have h0 : dS D D' (3 * π / 2) = 0 := by
    rw [dS, triplesI_D_floor hP, triplesI_D_floor hP', sub_self]
  have a1 := integral_E_shift' (dS D D') (fun t => dS D D' (be t + π)) (3 * π / 2)
    (be χ + π) (π / 2 + π) fun t => by simp only [be]; ring_nf
  rw [show 3 * π / 2 - (π / 2 + π) = 0 by ring,
    show be χ + π - (π / 2 + π) = χ by simp only [be]; ring] at a1
  rw [h0, a1]
  ring

/-! ## Proposition 9.6.1 in polarized form -/

/-- **Proposition 9.6.1** (polarized) on `L_θ(φ, θ − φ)` for `π/2 < θ < π`: the negative
second variation of `Q_θ` along the segment from `P` to `P*` is the quadratic expression
`sosS` of the proof of Theorem 9.6.2 in the support differences
`x = δa`, `y = δb`, `ϖ = δă`, `ϱ = δb̆`. -/
theorem two_mul_Qmix_subI (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hP : InTriplesI θ φ (θ - φ) K B D) (hP' : InTriplesI θ φ (θ - φ) K' B' D') :
    2 * (Qmix θ φ K B D K' B' D' - QθI θ φ (θ - φ) K B D - QθI θ φ (θ - φ) K' B' D') =
      Conc96.Sq.sosS θ φ (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
        (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π)) := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  have hKcap := hP.cap
  have hK'cap := hP'.cap
  have v1 := volumeReal_eq_volB hKcap.isCompact hKcap.convex hKcap.nonempty
  have v2 := volumeReal_eq_volB hK'cap.isCompact hK'cap.convex hK'cap.nonempty
  simp only [measureReal_def] at v1 v2
  have p1 := volB_polarI hθ1 hθ2 hKcap hP.grounded hK'cap hP'.grounded
  have p2 := tailD_polarI (by linarith) hP hP'
  have p3 := segD_polar (K := K) (K' := K') hs.ne' (triplesI_dS_D hP hP')
  have p4 := core_polar_W hs hKcap.isCompact hKcap.nonempty hK'cap.isCompact hK'cap.nonempty φ
    (θ - φ)
  have p5 := segB_polar (K := K) (K' := K') hs.ne' (triplesI_dS_B hP hP')
  have p6 := tailB_polarI (by linarith) hP hP'
  rw [QθI_eq_Qθ, QθI_eq_Qθ]
  unfold Qmix Qθ Conc96.Sq.sosS
  simp only [arcJ_eq_convJ, ← convB_self]
  beta_reduce
  linarith

/-- **Proposition 9.6.1 (quadraticity)** on `L_θ`: along a Minkowski segment,
`Q_θ(P_λ) = (1−λ)² Q_θ(P) + λ(1−λ) M(P, P*) + λ² Q_θ(P*)`. -/
theorem QθI_mix_expand (hθ1 : π / 2 < θ) (hθ2 : θ < π)
    (hP : InTriplesI θ φ (θ - φ) K B D) (hP' : InTriplesI θ φ (θ - φ) K' B' D')
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    QθI θ φ (θ - φ) (mix l K K') (mix l B B') (mix l D D') =
      (1 - l) ^ 2 * QθI θ φ (θ - φ) K B D + l * (1 - l) * Qmix θ φ K B D K' B' D' +
        l ^ 2 * QθI θ φ (θ - φ) K' B' D' := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  exact Qθ_mix_expand hs (capI_isConvexBody hP.cap) (capI_isConvexBody hP'.cap) hP.body_B hP'.body_B
    hP.body_D hP'.body_D hl0 hl1

end AngledSofa.Obtuse.PatternI
