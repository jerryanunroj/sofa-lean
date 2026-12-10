import SofaProof.Paper.Ch16_L1631Joint
import SofaProof.Paper.Ch13_T1363Full

/-!
# Theorem 13.6.3(a): the length decreases strictly on `[π/2, θ₁]`, and `L ≤ L_G`

Theorem 13.6.3(a): "The length decreases strictly on `[π/2, θ₁]` ... `0 < L ≤ L_G`", where
`L = θ − ψ − φ` along the five-phase family and `L_G = L(π/2)`.

## The printed proof (Section 16.4.3, "Continuation from the right angle")

On `[π/2, θ₁)` the solution is of Gerver type. "At every such match the derivative of the gap in
`k` at fixed `L` is positive by the moving-cut comparison [Lemma 16.3.1]. Hence `dL/dk < 0`",
by implicit differentiation `L' = −∂_θ𝒟/∂_L𝒟`, where the orientation `∂_L𝒟 > 0` "persists as
long as `L < H_max`, since the same elimination prevents the derivative from vanishing".

## The argument formalized here

We use the same ingredients in the following order.

1. **The bridge** (`branch_match`): at `θ ∈ [π/2, θ₁)` the five-phase root
   `(φ, ψ, λ) = fiveBranch θ` gives a zero of the gap `𝒟 = V − X(d)` and of the cut residual
   `d + 2Φ + L − θ` at prescribed lengths `L = θ − ψ − φ ≤ H_max`, `d = ψ − φ < L`: by
   uniqueness of the moment solution (Lemma 16.1.1, `Paper.L1622.Prm.unique`) the arms of the
   root are those of `uSol`, `vSol`, `VSol`; the reflected arm ends at `V = X(d)` by
   construction; and by the phase equations (16.4) and their uniqueness
   (`Paper.L1622.phase_unique`) `φ = Φ(θ, L, d)`.
2. **Joint smoothness** (`Ch16_L1631Joint.lean`): `𝒟` and the cut residual are differentiable
   jointly in `(θ, L, d)` (Section 16.2: "The moments and their solution are analytic in the
   parameters").
3. **The derivative of `L` never vanishes** (`hasDerivAt_len_ne_zero`): the branch
   `θ ↦ (θ, L(θ), d(θ))` is differentiable (`fiveBranch_contDiffOn`), and both residuals vanish
   along it. If `L'(θ) = 0`, the chain rule reduces the two equations to the moving cut at fixed
   `L` (`d' = (1 − 2Φ_θ)/(1 + 2Φ_d)`) and to `𝒟_θ + 𝒟_d d' = 0`, contradicting Lemma 16.3.1
   (`L1631G.lemma_16_3_1_cut`: this chain-rule value is positive). This is the paper's
   "the same elimination prevents the derivative from vanishing", applied to `L'` directly.
4. **The sign** (`clause_a_mono`): by Darboux's theorem a derivative that never vanishes on
   `(π/2, θ₁)` has one sign there. It is negative,
   since `L(θ₁) < π/4 < L_G = L(π/2)` (`clause_a_quarter`, `LG_gt_quarter`, from (V1) of
   Theorem 10.5.1 as in the paper). Hence `L` decreases strictly on `[π/2, θ₁]`.

Then `L ≤ L_G` on `[π/2, θ₁]` (`clause_a_LG_left`) and, with `clause_a_LG_right`, on all of
`[π/2, θ₂]` (`clause_a_LG_all`).

The route differs from the printed one in where the sign comes from. The paper reads the sign
of `∂_L𝒟` at the right angle (the gap is negative at `M` and first vanishes at `L_G`), keeps it
along the branch by simplicity, and then gets `L' < 0` from Lemma 16.3.1. Here Lemma 16.3.1 alone
gives `L' ≠ 0` at every point of `(π/2, θ₁)`, and the sign of `L'` is read from the end values
`L(θ₁) < π/4 < L_G`, both of which the paper also proves. No sign of `∂_L𝒟` is needed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology AngledSofa.ObtuseFive AngledSofa.FiveSofa AngledSofa.FiveSofa.Moments
  AngledSofa.Paper.L1622 AngledSofa.Paper.L1631G AngledSofa.Paper.L1631J

local notation "E3" => ℝ × ℝ × ℝ

/-- The length `L = θ − ψ − φ` along the five-phase family. -/
def monoLen (θ : ℝ) : ℝ := θ - (fiveBranch θ).2.1 - (fiveBranch θ).1

/-- The Gerver cut `d = ψ − φ` along the five-phase family. -/
def monoCut (θ : ℝ) : ℝ := (fiveBranch θ).2.1 - (fiveBranch θ).1

theorem monoLen_pi_div_two : monoLen (π / 2) = LG := rfl

/-! ## The bridge from the five-phase root to the gap at prescribed lengths -/

/-- **The Gerver root is a zero of the gap and of the cut residual** (Sections 16.1.1 and
16.3.2): at `θ ∈ [π/2, θ₁)`, with `L = θ − ψ − φ` and `d = ψ − φ`, we have `0 < L ≤ H_max`,
`0 < d < L`, `d + 2Φ(θ, L, d) = θ − L` and `V = X(d)`. -/
theorem branch_match {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₁) :
    θ ∈ Icc (π / 2) θ₂ ∧ 0 < monoLen θ ∧ monoLen θ ≤ θ₂ / 2 ∧ 0 < monoCut θ ∧
      monoCut θ < monoLen θ ∧ cutRes (monoLen θ) (θ, monoCut θ) = 0 ∧
      gapQ (monoLen θ) (θ, monoCut θ) = 0 := by
  have hθ2 : θ ∈ Ico (π / 2) θ₂ := ⟨hθ.1, hθ.2.trans θ₁_lt_θ₂⟩
  have hθI : θ ∈ Icc (π / 2) θ₂ := ⟨hθ2.1, hθ2.2.le⟩
  have hroot := gerverRoot_of hθ
  have hfb : fiveBranch θ = obtuseFivePhaseConstants θ := fiveBranch_of_lt hθ2.2
  unfold monoLen monoCut
  rw [hfb]
  set φ := (obtuseFivePhaseConstants θ).1 with hφdef
  set ψ := (obtuseFivePhaseConstants θ).2.1 with hψdef
  set lam := (obtuseFivePhaseConstants θ).2.2 with hlamdef
  obtain ⟨hφ, hφψ, hψ, -⟩ := id hroot
  have hLle : θ - ψ - φ ≤ θ₂ / 2 := (fiveBounds_root hθ2).L_le hψ
  obtain ⟨S, -⟩ := momentSetup_gerver hθ2 hroot hLle
  set L := θ - ψ - φ with hL
  set d := ψ - φ with hd
  have hL0 : 0 < L := S.L_pos
  have hdL : d < L := by rw [hd, hL]; linarith
  have hdI : d ∈ Icc 0 L := ⟨by rw [hd]; linarith, hdL.le⟩
  have hP := prm_of hθI hL0 hLle
  obtain ⟨hu, hv, hV⟩ := hP.unique hdI S.X_zero S.hX S.hY₁ S.hY₂ S.junction S.sine S.cosine
  have hs := hP.s_pos
  have hXe := L1611.PrmW.X_eq hs.ne' S.X_zero S.hX
  refine ⟨hθI, hL0, hLle, by rw [hd]; linarith, hdL, ?_, ?_⟩
  · -- the cut: `φ = Φ(θ, L, d)`
    have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
    have hπ : θ < π := by linarith [pi_pos, hθ2.2.trans θ₂_lt_two_pi_div_three]
    have hτ := tan_half_mul_sin_eq hθ0 hπ
    have E1 := Obtuse.PatternI.phaseA1955 (lam := lam) (φ := φ) hs.ne' hτ
    have E2 := Obtuse.PatternI.phaseB1955 (lam := lam) (φ := φ) hs.ne' hτ
    rw [← Y₁a_zero] at E2
    set u := (fI θ lam φ - tan (θ / 2)) / sin θ with hudef
    have hA : AT L d θ = sin θ * lam * sin φ + cos φ / 2 := by
      rw [← E1]; simp only [AT, Aph]; rw [← hu]
    have hB : BT L d θ = sin θ * lam * cos φ - sin φ / 2 := by
      rw [← E2]; simp only [BT, Bph]; rw [← hu, ← hv]
    have hAgt := hP.Aph_gt hdI
    have hBge := hP.Bph_ge hdI
    have hB0 : 0 < BT L d θ := by simp only [BT]; linarith
    have hA0 : 1 / 2 ≤ AT L d θ := by simp only [AT]; linarith
    obtain ⟨h1, h2⟩ := phiOf_spec hA0 hB0
    have heq : φ * 1 = PhT L d θ := by
      have hφπ : φ ≤ π / 2 := by
        linarith [hθ2.2.trans θ₂_lt_two_pi_div_three, pi_pos]
      have hrel : AT L d θ * cos φ - BT L d θ * sin φ = 1 / 2 := by
        rw [hA, hB]; nlinarith [sin_sq_add_cos_sq φ]
      rw [mul_one]
      exact phase_unique (by linarith) hB0 ⟨hφ.le, hφπ⟩ ⟨h1.1, h1.2.le⟩ hrel h2
    simp only [cutRes]
    rw [← heq, hd, hL]; ring
  · -- the gap: the reflected arm ends at `V = X(d)`
    simp only [gapQ]
    rw [← hV, Xs, ← hu, ← hXe, S.pw_of_ge (le_of_lt hdL)]
    simp only [Za, Xa, hL, hd]
    ring_nf

/-! ## The derivative of the length never vanishes on `(π/2, θ₁)` -/

theorem differentiableAt_fiveBranch {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    DifferentiableAt ℝ fiveBranch θ :=
  (fiveBranch_contDiffOn.contDiffAt (Icc_mem_nhds hθ.1 hθ.2)).differentiableAt (by norm_num)

theorem differentiableAt_monoLen {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    DifferentiableAt ℝ monoLen θ := by
  have h := differentiableAt_fiveBranch hθ
  exact (differentiableAt_id.sub h.snd.fst).sub h.fst

theorem differentiableAt_monoCut {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    DifferentiableAt ℝ monoCut θ := by
  have h := differentiableAt_fiveBranch hθ
  exact h.snd.fst.sub h.fst

/-- A function vanishing near a point has derivative zero there. -/
theorem hasDerivAt_zero_of_eventually {f : ℝ → ℝ} {x : ℝ} (h : ∀ᶠ y in 𝓝 x, f y = 0) :
    HasDerivAt f 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h

/-- **The derivative of `L` never vanishes on `(π/2, θ₁)`** (Section 16.4.3, "the same
elimination prevents the derivative from vanishing", with Lemma 16.3.1). -/
theorem hasDerivAt_len_ne_zero {θ₀ L' : ℝ} (hθ₀ : θ₀ ∈ Ioo (π / 2) θ₁)
    (hL' : HasDerivAt monoLen L' θ₀) : L' ≠ 0 := by
  intro hL0'
  subst hL0'
  have hθ2 : θ₀ ∈ Ioo (π / 2) θ₂ := ⟨hθ₀.1, hθ₀.2.trans θ₁_lt_θ₂⟩
  obtain ⟨hθI, hL0, hLle, hd0, hdL, hcut, hgap⟩ := branch_match ⟨hθ₀.1.le, hθ₀.2⟩
  set L₀ := monoLen θ₀ with hL₀
  set d₀ := monoCut θ₀ with hd₀
  have hdI : d₀ ∈ Icc 0 L₀ := ⟨hd0.le, hdL.le⟩
  -- the branch curve and the two residuals along it
  set D' := deriv monoCut θ₀ with hD'
  have hDd : HasDerivAt monoCut D' θ₀ := (differentiableAt_monoCut hθ2).hasDerivAt
  have hγ : HasDerivAt (fun θ => ((θ, monoLen θ, monoCut θ) : ℝ × ℝ × ℝ))
      ((1 : ℝ), (0 : ℝ), D') θ₀ := (hasDerivAt_id θ₀).prodMk (hL'.prodMk hDd)
  have hnear : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ico (π / 2) θ₁ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hθ₀.1 hθ₀.2) fun θ h => ⟨h.1.le, h.2⟩
  have hG := (diff_gap3 hθI hL0 hLle hdI).hasFDerivAt
  have hC := (diff_cut3 hθI hL0 hLle hdI).hasFDerivAt
  have hG0 : HasDerivAt (fun θ => gap3 (θ, monoLen θ, monoCut θ)) 0 θ₀ :=
    hasDerivAt_zero_of_eventually (hnear.mono fun θ h => (branch_match h).2.2.2.2.2.2)
  have hC0 : HasDerivAt (fun θ => cut3 (θ, monoLen θ, monoCut θ)) 0 θ₀ :=
    hasDerivAt_zero_of_eventually (hnear.mono fun θ h => (branch_match h).2.2.2.2.2.1)
  have eG' := hG.comp_hasDerivAt θ₀ hγ
  have eC' := hC.comp_hasDerivAt θ₀ hγ
  have eG := eG'.unique hG0
  have eC := eC'.unique hC0
  -- linearity
  have hsplit : ((1 : ℝ), (0 : ℝ), D') = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      D' • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at eG eC
  -- Lemma 16.3.1 at `(θ₀, L₀)`
  have hR : θ₀ ∈ GRange L₀ := ⟨hθI, d₀, hdI, hcut⟩
  have hgc : gcut L₀ θ₀ = d₀ := gcut_unique hL0 hLle hR hdI hcut
  obtain ⟨Dl, hDl, -, ⟨Dθ, Dd, Φθ, Φd, h1, h2, h3, h4, hP, hval⟩, -⟩ :=
    lemma_16_3_1_cut hL0 hLle hR (by rw [hgc]; exact hgap)
  rw [hgc] at h1 h2 h3 h4
  -- identify the partial derivatives
  have line1 : HasDerivAt (fun t => ((t, L₀, d₀) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) θ₀ :=
    (hasDerivAt_id θ₀).prodMk ((hasDerivAt_const θ₀ L₀).prodMk (hasDerivAt_const θ₀ d₀))
  have line3 : HasDerivAt (fun t => ((θ₀, L₀, t) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) d₀ :=
    (hasDerivAt_const d₀ θ₀).prodMk ((hasDerivAt_const d₀ L₀).prodMk (hasDerivAt_id d₀))
  have gθ : fderiv ℝ gap3 (θ₀, L₀, d₀) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = Dθ := by
    have := hG.comp_hasDerivAt θ₀ line1
    exact this.unique h1
  have gd : fderiv ℝ gap3 (θ₀, L₀, d₀) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = Dd := by
    have := hG.comp_hasDerivAt d₀ line3
    exact this.unique h2
  have cθ : fderiv ℝ cut3 (θ₀, L₀, d₀) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = 2 * Φθ - 1 := by
    have hc := hC.comp_hasDerivAt θ₀ line1
    refine hc.unique ?_
    have : HasDerivAt (fun t => d₀ + 2 * PhT L₀ d₀ t + L₀ - t) (2 * Φθ - 1) θ₀ :=
      ((((hasDerivAt_const θ₀ d₀).add (h3.const_mul 2)).add_const L₀).sub
        (hasDerivAt_id θ₀)).congr_deriv (by ring)
    exact this
  have cd : fderiv ℝ cut3 (θ₀, L₀, d₀) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = 1 + 2 * Φd := by
    have hc := hC.comp_hasDerivAt d₀ line3
    refine hc.unique ?_
    have : HasDerivAt (fun t => t + 2 * PhT L₀ t θ₀ + L₀ - θ₀) (1 + 2 * Φd) d₀ :=
      ((((hasDerivAt_id d₀).add (h4.const_mul 2)).add_const L₀).sub_const θ₀)
    exact this
  rw [gθ, gd] at eG
  rw [cθ, cd] at eC
  -- `d' = (1 − 2Φ_θ)/(1 + 2Φ_d)`, so the chain-rule value of Lemma 16.3.1 vanishes
  have hD'v : D' = (1 - 2 * Φθ) / (1 + 2 * Φd) := by
    rw [eq_div_iff hP.ne']; linarith
  rw [← hD'v] at hval
  have : Dl = 0 := by rw [hval]; linarith
  linarith

/-! ## Theorem 13.6.3(a): the strict decrease and `L ≤ L_G` -/

/-- **Theorem 13.6.3(a): the length decreases strictly on `[π/2, θ₁]`.** Along the five-phase
family, `L = θ − ψ − φ` is strictly decreasing on `[π/2, θ₁]` (Section 16.4.3: "its length
decreases all the way to the switch"). -/
theorem clause_a_mono :
    StrictAntiOn (fun θ => θ - (fiveBranch θ).2.1 - (fiveBranch θ).1) (Icc (π / 2) θ₁) := by
  change StrictAntiOn monoLen (Icc (π / 2) θ₁)
  have hsub : Icc (π / 2) θ₁ ⊆ Icc (π / 2) θ₂ := Icc_subset_Icc le_rfl θ₁_lt_θ₂.le
  have hcont : ContinuousOn monoLen (Icc (π / 2) θ₁) := by
    have h := (fiveBranch_contDiffOn.continuousOn).mono hsub
    exact (continuousOn_id.sub (continuous_fst.comp_continuousOn
      (continuous_snd.comp_continuousOn h))).sub (continuous_fst.comp_continuousOn h)
  have hdiff : ∀ x ∈ Ioo (π / 2) θ₁, HasDerivAt monoLen (deriv monoLen x) x := fun x hx =>
    (differentiableAt_monoLen ⟨hx.1, hx.2.trans θ₁_lt_θ₂⟩).hasDerivAt
  have hne : ∀ x ∈ Ioo (π / 2) θ₁, deriv monoLen x ≠ 0 := fun x hx =>
    hasDerivAt_len_ne_zero hx (hdiff x hx)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (π / 2) θ₁)
      (fun x hx => (hdiff x hx).hasDerivWithinAt) hne with hneg | hpos
  · exact strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont (by rwa [interior_Icc])
  · exfalso
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (by rwa [interior_Icc])
    have hlt := hmono ⟨le_rfl, pi_div_two_lt_θ₁.le⟩ ⟨pi_div_two_lt_θ₁.le, le_rfl⟩ pi_div_two_lt_θ₁
    rw [monoLen_pi_div_two] at hlt
    have hq := clause_a_quarter θ₁ ⟨le_rfl, θ₁_lt_θ₂.le⟩
    have := LG_gt_quarter
    change monoLen θ₁ < π / 4 at hq
    linarith

/-- **Theorem 13.6.3(a), `L ≤ L_G` on `[π/2, θ₁]`**, from the strict decrease and
`L(π/2) = L_G`; the inequality is strict for `θ > π/2`. -/
theorem clause_a_LG_left :
    ∀ θ ∈ Icc (π / 2) θ₁, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 ≤ LG := fun θ hθ => by
  rcases eq_or_lt_of_le hθ.1 with e | e
  · subst e; exact le_rfl
  · exact (clause_a_mono ⟨le_rfl, pi_div_two_lt_θ₁.le⟩ hθ e).le

/-- **Theorem 13.6.3(a), `L ≤ L_G` on `[π/2, θ₂]`**, with equality only at `π/2`. -/
theorem clause_a_LG_all :
    (∀ θ ∈ Icc (π / 2) θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 ≤ LG) ∧
      ∀ θ ∈ Ioc (π / 2) θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < LG := by
  have hlt : ∀ θ ∈ Ioc (π / 2) θ₂, θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < LG := by
    intro θ hθ
    rcases le_or_gt θ θ₁ with h | h
    · exact clause_a_mono ⟨le_rfl, pi_div_two_lt_θ₁.le⟩ ⟨hθ.1.le, h⟩ hθ.1
    · exact clause_a_LG_right θ ⟨h.le, hθ.2⟩
  refine ⟨fun θ hθ => ?_, hlt⟩
  rcases eq_or_lt_of_le hθ.1 with e | e
  · subst e; exact le_rfl
  · exact (hlt θ ⟨e, hθ.2⟩).le

end AngledSofa.Paper.T1363
