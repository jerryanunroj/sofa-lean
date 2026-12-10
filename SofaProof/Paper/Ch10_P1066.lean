import SofaProof.Acute.Uniq2RegFive

/-!
# Proposition 10.6.6: the five-phase niche

**Proposition 10.6.6 (The five-phase niche).** At the solution of Theorem 10.5.1 put
`x_L = c_β(0)₁`, `x_R = c_α(θ)₁`.
(i) The arc `Σ` of Theorem 10.6.4 is the graph of a continuous `Y` on `[x_L, x_R]`, with endpoint
values zero and `0 < Y < 1` in the interior.
(ii) The rectangle `[x_L, x_R] × [0, 1]` lies in `K`, and the open arc lies in `int K`.
(iii) `N(K) = {(x, y) : x_L < x < x_R, 0 ≤ y < Y(x)}`.

## Formalization

The solution of Theorem 10.5.1 is given by constants with `φ* < θ ≤ π/2` and
`FivePhaseSpec θ φ ψ lam` (by Proposition 10.5.2 these are the solution). `K` is the five-phase
cap `FiveSofa.cap θ f` (`= Acute.fiveCap θ φ ψ lam`), `f = fivePhaseArm θ φ ψ lam`.
`Σ = E_D|[0, ψ] ∪ q|[φ, θ − φ] ∪ E_B|[θ − ψ, θ]` is `FiveSofa.RA.Setup.sigma θ φ ψ lam`, and `Y` is
`FiveSofa.RA.Setup.sigH θ φ ψ lam`. We have `x_L = c_β(0)₁ = E_D(0)₁` and
`x_R = c_α(θ)₁ = E_B(θ)₁` (`RA.Setup.ED1_zero`, `RA.Setup.EB1_self`).

Most ingredients were already proved (in `Acute/Uniq2RegFive.lean`, where they are labeled
"Proposition 8.4.2"): continuity `continuousOn_sigH`, endpoint values `sigH_xL`, `sigH_xR`, the
bound `sigH_lt_one` (from the strict form of Proposition A.5.1), the rectangle `inCap_rect`, and
(iii) `mem_niche_iff`. New here: the graph identity `Σ = graph Y` (`prop1066_sigma_eq`), the
strict positivity `0 < Y` in the interior (`prop1066_sigH_pos`), and the open arc in `int K`
(`prop1066_arc_interior`).

## Proof (as printed)

`q₁` decreases strictly and `q₂` rises from zero to its midpoint maximum (less than one by
Proposition A.5.1) and returns to zero. The tails have velocity `(ρ − 1) v` with `ρ < 1`, so the
tail rises from `(x_L, 0)` to `q(θ − φ)`; following the core backward increases the abscissa
strictly, and the reflected tail completes the graph at `(x_R, 0)`. This proves (i). Downward
closure of `K` beneath its top edge gives (ii). For (iii), Theorem 10.6.4(d) excludes every open
wedge, and Lemma 8.5.5 gives the region.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology FivePhase AngledSofa.FiveSofa
open scoped RealInnerProductSpace

section Five

variable {θ φ ψ lam : ℝ} (S : FiveSofa.RA.Setup θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- `E_B` moves strictly down on `[θ − ψ, θ]` (velocity `(ρ_α − 1) v_α`, `ρ_α < 1`). -/
theorem prop1066_EB2_strictAntiOn : StrictAntiOn (EB2 θ 𝔣) (Icc (θ - ψ) θ) := by
  have hpiece : ∀ a b, θ - ψ ≤ a → b ≤ θ → (∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b) →
      StrictMonoOn (fun x => -EB2 θ 𝔣 x) (Icc a b) := fun a b ha hb hbr =>
    strictMonoOn_Icc_of_deriv (continuous_EB2 S.hf).neg.continuousOn
      (fun x hx => (S.hasDerivAt_EB2 (S.Ioo_not_mem_breaks hx hbr)).neg) fun x hx =>
        neg_pos.2 (mul_neg_of_neg_of_pos
          (by linarith [S.rhoA_lt_one (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩])
          (sin_pos_of_pos_of_lt_pi (by linarith [hx.2])
            (by linarith [hx.1, S.ψθ, S.h1, pi_pos])))
  have hbr : ∀ a b : ℝ, (φ ≤ a ∨ b ≤ φ) → (θ - ψ ≤ a ∨ b ≤ θ - ψ) → (θ - φ ≤ a ∨ b ≤ θ - φ) →
      ∀ c ∈ breaks θ φ ψ, c ∉ Ioo a b := by
    intro a b h1 h2 h3 c hc hcab
    simp only [breaks, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · rcases h1 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h2 with h | h <;> linarith [hcab.1, hcab.2]
    · rcases h3 with h | h <;> linarith [hcab.1, hcab.2]
  have h2 := hpiece (θ - ψ) (θ - φ) le_rfl (by linarith [S.φpos])
    (hbr _ _ (Or.inl S.φ_lt_θψ.le) (Or.inl le_rfl) (Or.inr le_rfl))
  have h3 := hpiece (θ - φ) θ S.θψ_lt_θφ.le le_rfl
    (hbr _ _ (Or.inl S.φ_lt_θφ.le) (Or.inl S.θψ_lt_θφ.le) (Or.inl le_rfl))
  have := StrictMonoOn.Icc_glue h2 h3 S.θψ_lt_θφ.le (by linarith [S.φpos])
  intro x hx y hy hxy
  have := this hx hy hxy
  simp only at this
  linarith

theorem prop1066_EB2_pos {u : ℝ} (hu : u ∈ Ico (θ - ψ) θ) : 0 < EB2 θ 𝔣 u := by
  have := prop1066_EB2_strictAntiOn S ⟨hu.1, hu.2.le⟩ ⟨S.θψ_le, le_rfl⟩ hu.2
  rwa [S.EB2_self] at this

theorem prop1066_ED2_pos {u : ℝ} (hu : u ∈ Ioc 0 ψ) : 0 < ED2 θ 𝔣 u := by
  rw [ED2_eq S.hf]
  exact prop1066_EB2_pos S ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The core stays strictly above the floor. -/
theorem prop1066_Q2_pos {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : 0 < Q2 θ 𝔣 t := by
  have hQφ : 0 < Q2 θ 𝔣 φ := by
    rw [S.match2]
    exact prop1066_EB2_pos S ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩
  have hφ2 : φ ≤ θ / 2 := by linarith [S.φψ, S.ψθ]
  have hφmem : φ ∈ Icc 0 (θ / 2) := ⟨S.φpos.le, hφ2⟩
  rcases le_total t (θ / 2) with h | h
  · exact hQφ.trans_le (S.Q2_monotoneOn hφmem ⟨by linarith [ht.1, S.φpos], h⟩ ht.1)
  · rw [← Q2_sub S.hs.ne' S.hf t]
    exact hQφ.trans_le (S.Q2_monotoneOn hφmem ⟨by linarith [ht.2, S.φpos], by linarith⟩
      (by linarith [ht.2]))

/-- **Proposition 10.6.6 (i)**: `0 < Y` on `(x_L, x_R)`. -/
theorem prop1066_sigH_pos {x : ℝ} (hx : x ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)) :
    0 < RA.Setup.sigH θ φ ψ lam x := by
  unfold RA.Setup.sigH
  split_ifs with h1 h2
  · obtain ⟨hm, he⟩ := S.σD_spec ⟨hx.1.le, h1⟩
    refine prop1066_ED2_pos S ⟨lt_of_le_of_ne hm.1 fun h0 => ?_, hm.2⟩
    rw [← h0] at he
    linarith [hx.1]
  · obtain ⟨hm, -⟩ := S.σQ_spec ⟨(not_le.mp h1).le, h2⟩
    exact prop1066_Q2_pos S hm
  · obtain ⟨hm, he⟩ := S.σB_spec ⟨(not_le.mp h2).le, hx.2.le⟩
    refine prop1066_EB2_pos S ⟨hm.1, lt_of_le_of_ne hm.2 fun h0 => ?_⟩
    rw [h0] at he
    linarith [hx.2]

/-- **Proposition 10.6.6 (i)**: the arc `Σ` is the graph of `Y` over `[x_L, x_R]`. -/
theorem prop1066_sigma_eq :
    RA.Setup.sigma θ φ ψ lam =
      (fun x => FiveSofa.pt x (RA.Setup.sigH θ φ ψ lam x)) '' Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) := by
  have hψ0 : (0 : ℝ) ≤ ψ := by linarith [S.φpos, S.φψ]
  apply Subset.antisymm
  · rintro p ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
    · -- the `D`-tail
      have hx1 : ED1 θ 𝔣 u ≤ Q1 θ 𝔣 (θ - φ) := by
        rw [← S.ED1_psi]; exact S.ED1_strictMonoOn.monotoneOn hu ⟨hψ0, le_rfl⟩ hu.2
      have hx0 : ED1 θ 𝔣 0 ≤ ED1 θ 𝔣 u :=
        S.ED1_strictMonoOn.monotoneOn ⟨le_rfl, hψ0⟩ hu hu.1
      refine ⟨ED1 θ 𝔣 u, ⟨hx0, hx1.trans (S.a1_lt_a2.trans S.a2_lt_xR).le⟩, ?_⟩
      beta_reduce
      rw [RA.Setup.sigH, if_pos hx1, S.σD_eq hu]
    · -- the core
      have hu' := S.mem_core_sub hu
      have hx1 : Q1 θ 𝔣 u ≤ Q1 θ 𝔣 φ := S.Q1_strictAntiOn.antitoneOn S.mem_φ hu' hu.1
      have hx0 : Q1 θ 𝔣 (θ - φ) ≤ Q1 θ 𝔣 u :=
        S.Q1_strictAntiOn.antitoneOn hu' (S.mem_core_sub ⟨S.φ_lt_θφ.le, le_rfl⟩) hu.2
      refine ⟨Q1 θ 𝔣 u, ⟨S.xL_lt_a1.le.trans hx0, hx1.trans S.a2_lt_xR.le⟩, ?_⟩
      rcases hx0.lt_or_eq with hlt | heq
      · beta_reduce
        rw [RA.Setup.sigH, if_neg (not_le.2 hlt), if_pos hx1, S.σQ_eq hu]
      · -- the junction `q(θ − φ) = E_D(ψ)`
        have hu2 : u = θ - φ := S.Q1_strictAntiOn.injOn hu'
          (S.mem_core_sub ⟨S.φ_lt_θφ.le, le_rfl⟩) heq.symm
        subst hu2
        beta_reduce
        rw [RA.Setup.sigH, if_pos le_rfl, ← S.ED1_psi, S.σD_eq ⟨hψ0, le_rfl⟩, S.ED2_psi]
    · -- the `B`-tail
      have hx0 : Q1 θ 𝔣 φ ≤ EB1 θ 𝔣 u := by
        rw [S.match1]; exact S.EB1_strictMonoOn.monotoneOn ⟨le_rfl, S.θψ_le⟩ hu hu.1
      have hx1 : EB1 θ 𝔣 u ≤ EB1 θ 𝔣 θ :=
        S.EB1_strictMonoOn.monotoneOn hu ⟨S.θψ_le, le_rfl⟩ hu.2
      refine ⟨EB1 θ 𝔣 u, ⟨(S.xL_lt_a1.trans S.a1_lt_a2).le.trans hx0, hx1⟩, ?_⟩
      have hn1 : ¬ EB1 θ 𝔣 u ≤ Q1 θ 𝔣 (θ - φ) := not_le.2 (S.a1_lt_a2.trans_le hx0)
      rcases hx0.lt_or_eq with hlt | heq
      · beta_reduce
        rw [RA.Setup.sigH, if_neg hn1, if_neg (not_le.2 hlt), S.σB_eq hu]
      · -- the junction `q(φ) = E_B(θ − ψ)`
        have hu2 : u = θ - ψ := by
          rw [S.match1] at heq
          exact S.EB1_strictMonoOn.injOn hu ⟨le_rfl, S.θψ_le⟩ heq.symm
        subst hu2
        beta_reduce
        rw [RA.Setup.sigH, if_neg hn1, if_pos heq.ge, ← S.match1,
          S.σQ_eq ⟨le_rfl, S.φ_lt_θφ.le⟩, S.match2]
  · rintro p ⟨x, hx, rfl⟩
    exact (S.sigma_point hx).1

/-- **Proposition 10.6.6 (i)**, under the hypotheses of Theorem 10.5.1 (`φ* < θ`): `Σ` is the graph
of the continuous function `Y` on `[x_L, x_R]`, `Y(x_L) = Y(x_R) = 0` and `0 < Y < 1` on
`(x_L, x_R)`. -/
theorem prop1066_i (hθ : φStar < θ) :
    RA.Setup.sigma θ φ ψ lam =
        (fun x => FiveSofa.pt x (RA.Setup.sigH θ φ ψ lam x)) '' Icc (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ) ∧
      ContinuousOn (RA.Setup.sigH θ φ ψ lam) (Icc (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ)) ∧
      RA.Setup.sigH θ φ ψ lam (Cb1 θ 𝔣 0) = 0 ∧ RA.Setup.sigH θ φ ψ lam (Ca1 θ 𝔣 θ) = 0 ∧
      ∀ x ∈ Ioo (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ),
        0 < RA.Setup.sigH θ φ ψ lam x ∧ RA.Setup.sigH θ φ ψ lam x < 1 := by
  have hφ := two_mul_add_pi_le_of_root hθ S.h1 S.spec.root
  have hcos : cos (θ / 2 + (θ - φ)) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [S.φpos, pi_pos, S.h1])
  rw [← S.ED1_zero, ← S.EB1_self]
  exact ⟨prop1066_sigma_eq S, S.continuousOn_sigH, S.sigH_xL, S.sigH_xR, fun x hx =>
    ⟨prop1066_sigH_pos S hx, S.sigH_lt_one hcos (Ioo_subset_Icc_self hx)⟩⟩

omit S in
/-- The open box `(x_L, x_R) × (0, 1)` is open. -/
theorem prop1066_isOpen_box :
    IsOpen {p : ℝ² | p 0 ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) ∧ p 1 ∈ Ioo 0 1} :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- **Proposition 10.6.6 (ii)**, the open arc lies in `int K`. -/
theorem prop1066_arc_interior (hθ : φStar < θ) :
    (fun x => FiveSofa.pt x (RA.Setup.sigH θ φ ψ lam x)) '' Ioo (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ) ⊆
      interior (cap θ 𝔣) := by
  obtain ⟨-, -, -, -, hY⟩ := prop1066_i S hθ
  rintro _ ⟨x, hx, rfl⟩
  refine interior_mono S.box_subset_cap ?_
  rw [prop1066_isOpen_box.interior_eq]
  rw [← S.ED1_zero, ← S.EB1_self] at hx
  refine ⟨by simpa using hx, ?_⟩
  rw [S.ED1_zero, S.EB1_self] at hx
  simpa using hY x hx

/-- **Proposition 10.6.6 (ii)**: the rectangle `[x_L, x_R] × [0, 1]` lies in `K`, and the open arc
lies in `int K`. -/
theorem prop1066_ii (hθ : φStar < θ) :
    {p : ℝ² | p 0 ∈ Icc (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ) ∧ p 1 ∈ Icc 0 1} ⊆ cap θ 𝔣 ∧
      (fun x => FiveSofa.pt x (RA.Setup.sigH θ φ ψ lam x)) '' Ioo (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ) ⊆
        interior (cap θ 𝔣) :=
  ⟨fun p hp => S.inCap_rect hp.1 hp.2, prop1066_arc_interior S hθ⟩

/-- **Proposition 10.6.6 (iii)** (`RA.Setup.mem_niche_iff`): a point of the cap lies in the niche
(some open wedge at a time `t ∈ [0, θ]` contains it) iff `x_L < x < x_R` and `0 ≤ y < Y(x)`. -/
theorem prop1066_iii (hθ : φStar < θ) (x y : ℝ) :
    (InCap θ 𝔣 x y ∧ ¬ (InCap θ 𝔣 x y ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ 𝔣 t x y)) ↔
      x ∈ Ioo (Cb1 θ 𝔣 0) (Ca1 θ 𝔣 θ) ∧ y ∈ Ico 0 (RA.Setup.sigH θ φ ψ lam x) := by
  have hφ := two_mul_add_pi_le_of_root hθ S.h1 S.spec.root
  have hH := RA.fiveHeight S.h0 S.h1 S.spec hφ
  rw [← S.ED1_zero, ← S.EB1_self]
  exact S.mem_niche_iff hH x y

end Five

end AngledSofa.Paper
