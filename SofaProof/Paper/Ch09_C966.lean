import SofaProof.Acute.BalCrit
import SofaProof.Obtuse.PatternI.S1961Defs

/-!
# Corollary 9.6.6 (Balance of contact lengths), general cuts and angles

The remark after Proposition 9.6.5 extends Propositions 9.6.1 and 9.6.5 to all
`0 < φ < χ < θ < π`, with `χ` in place of `θ − φ`. **Corollary 9.6.6** is stated with these
general cuts and angles: if `σ_K` has no atoms at `α(0)`, `β(θ)`, if, as measures on `(0, θ)`,

  `σ^α_K = G 𝟙_I dt + σ̆_B`,   `σ^β_K = F 𝟙_I dt + σ̆_D`,   `I = [φ, χ]`,           (9.5)

with `F = (f − τ)/s`, `G = (g − τ)/s`, and if `a + p = 1` `σ̆_B`-a.e. and `b + r = 1`
`σ̆_D`-a.e., then the first variation of Proposition 9.6.5 toward any admissible triple is
nonpositive.

Here the first variation is the right-hand side of Proposition 9.6.5 with general `χ`
(`cor966FirstVar`):

  `DQ_θ = ∫_J δh dσ_K − ∫_φ^χ (G δa + F δb) dt + ∫_{(φ,θ)} δp dσ̆_B + ∫_{(0,χ)} δr dσ̆_D`.

For `χ = θ − φ` it is `Acute.firstVarθ` (`cor966FirstVar_eq_firstVarθ`). The balance (9.5) is
written as in `Acute.ContactBalance`, with the signed core density split into its positive and
negative parts: `σ^α_K + G⁻ 𝟙_I dt = G⁺ 𝟙_I dt + σ̆_B` (`Cor966Balance`).

* `cor966`: **Corollary 9.6.6**, for `0 < φ < χ < θ < π`. Only what the proof uses is assumed:
  `K` and the competitor `K*` are compact, nonempty, with `h(π/2) = 1` (the top support is
  fixed); the tail bodies are compact and nonempty; the competitor satisfies the wall
  inequalities `h_{K*}(α(t)) + h_{B*}(α(t) + π) ≤ 1` on `(φ, θ)` and
  `h_{K*}(β(t)) + h_{D*}(β(t) + π) ≤ 1` on `(0, χ)`. The join conditions `X_B = q^R`,
  `Y_D = q^L` of Proposition 9.6.5 are needed only to identify `DQ_θ` with the derivative and
  are not assumed here.
* `cor966_triplesI`: the corollary for the obtuse triples `L_θ(φ, χ)` of Definition 19.2.1
  (`Obtuse.PatternI.InTriplesI θ φ χ`, any `0 < φ < χ < θ`, `π/2 < θ < π`).
* `cor966_triples`: the corollary for the acute triples `L_θ` of Definition 9.4.6
  (`Acute.InTriples`, `χ = θ − φ`, `0 < θ ≤ π/2`); this is `Acute.BalCrit.firstVarθ_nonpos`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter
open AngledSofa.Acute AngledSofa.Acute.BalCrit
open scoped RealInnerProductSpace ENNReal

/-- `σ̆_D(A) = σ_D(β(A) + π)` on `(0, χ)`, extended by zero. -/
def cor966SigD (χ : ℝ) (D : Set ℝ²) : Measure ℝ :=
  ((sigmaK D).map (fun ψ => ψ - π - π / 2)).restrict (Ioo 0 χ)

/-- `g⁺ 𝟙_I dt`, `I = [φ, χ]`. -/
def cor966Core (φ χ : ℝ) (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc φ χ)).withDensity (fun t => ENNReal.ofReal (g t))

/-- **Proposition 9.6.5**, the right-hand side, for general cuts `0 < φ < χ < θ`: with `δ` the
change of each support function, `F = (f − τ)/s`, `G = (g − τ)/s` and `J = [α(0), β(θ)]`,
`DQ_θ = ∫_J δh dσ_K − ∫_φ^χ (G δa + F δb) dt + ∫_{(φ,θ)} δp dσ̆_B + ∫_{(0,χ)} δr dσ̆_D`. -/
def cor966FirstVar (θ φ χ : ℝ) (K B D K' B' D' : Set ℝ²) : ℝ :=
  (∫ ψ in Icc (al θ 0) (be θ), (supportFn K' ψ - supportFn K ψ) ∂(sigmaK K)) -
    (∫ t in φ..χ, (capArmG θ K t * (supportFn K' (al θ t) - supportFn K (al θ t)) +
      capArmF θ K t * (supportFn K' (be t) - supportFn K (be t)))) +
    (∫ t, (supportFn B' (al θ t + π) - supportFn B (al θ t + π)) ∂(brSigB θ φ B)) +
    (∫ t, (supportFn D' (be t + π) - supportFn D (be t + π)) ∂(cor966SigD χ D))

/-- For `χ = θ − φ` the general first variation is `Acute.firstVarθ`. -/
theorem cor966FirstVar_eq_firstVarθ (θ φ : ℝ) (K B D K' B' D' : Set ℝ²) :
    cor966FirstVar θ φ (θ - φ) K B D K' B' D' = firstVarθ θ φ K B D K' B' D' := rfl

/-- **The hypotheses of Corollary 9.6.6** with general cuts: `σ_K` has no atoms at `α(0)`,
`β(θ)`; the balance (9.5) on `(0, θ)` with `I = [φ, χ]`; and `a + p = 1` `σ̆_B`-a.e.,
`b + r = 1` `σ̆_D`-a.e. -/
structure Cor966Balance (θ φ χ : ℝ) (K B D : Set ℝ²) : Prop where
  noAtom_left : sigmaK K {al θ 0} = 0
  noAtom_right : sigmaK K {be θ} = 0
  balance_al : sigAl θ K + cor966Core φ χ (fun t => -capArmG θ K t) =
    cor966Core φ χ (capArmG θ K) + brSigB θ φ B
  balance_be : sigBe θ K + cor966Core φ χ (fun t => -capArmF θ K t) =
    cor966Core φ χ (capArmF θ K) + cor966SigD χ D
  contactB : ∀ᵐ t ∂(brSigB θ φ B), supportFn K (al θ t) + supportFn B (al θ t + π) = 1
  contactD : ∀ᵐ t ∂(cor966SigD χ D), supportFn K (be t) + supportFn D (be t + π) = 1

/-- For `χ = θ − φ`, `Acute.ContactBalance` gives the hypotheses of the general corollary. -/
theorem Cor966Balance.of_contactBalance {θ φ : ℝ} {K B D : Set ℝ²}
    (h : ContactBalance θ φ K B D) : Cor966Balance θ φ (θ - φ) K B D :=
  ⟨h.noAtom_left, h.noAtom_right, h.balance_al, h.balance_be, h.contactB, h.contactD⟩

theorem cor966Core_eq (φ χ : ℝ) (g : ℝ → ℝ) : cor966Core φ χ g = coreDens (φ + χ) φ g := by
  unfold cor966Core coreDens
  rw [add_sub_cancel_left]

variable {θ φ χ : ℝ} {K B D K' B' D' : Set ℝ²}

/-- **Corollary 9.6.6 (Balance of contact lengths)**, for general cuts and angles
`0 < φ < χ < θ < π`. Let `K`, `K*` be compact nonempty with `h_K(π/2) = h_{K*}(π/2) = 1`, and
`B, D, B*, D*` compact nonempty. Suppose `σ_K` has no atoms at `α(0)`, `β(θ)`, the balance
(9.5) holds with `I = [φ, χ]`, `a + p = 1` `σ̆_B`-a.e. and `b + r = 1` `σ̆_D`-a.e. If the
competitor satisfies the wall inequalities on `(φ, θ)` and `(0, χ)`, the first variation of
Proposition 9.6.5 toward it is nonpositive. -/
theorem cor966 (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π)
    (hKc : IsCompact K) (hKne : K.Nonempty) (hKtop : supportFn K (π / 2) = 1)
    (hBc : IsCompact B) (hBne : B.Nonempty) (hDc : IsCompact D) (hDne : D.Nonempty)
    (hC : Cor966Balance θ φ χ K B D)
    (hK'c : IsCompact K') (hK'ne : K'.Nonempty) (hK'top : supportFn K' (π / 2) = 1)
    (hB'c : IsCompact B') (hB'ne : B'.Nonempty) (hD'c : IsCompact D') (hD'ne : D'.Nonempty)
    (hwB : ∀ t ∈ Ioo φ θ, supportFn K' (al θ t) + supportFn B' (al θ t + π) ≤ 1)
    (hwD : ∀ t ∈ Ioo 0 χ, supportFn K' (be t) + supportFn D' (be t + π) ≤ 1) :
    cor966FirstVar θ φ χ K B D K' B' D' ≤ 0 := by
  have hpi := pi_pos
  have hθ0 : 0 < θ := by linarith
  have hsθ : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ
  obtain ⟨R, -, hR⟩ := exists_radius hKc hKne
  obtain ⟨R', -, hR'⟩ := exists_radius hK'c hK'ne
  obtain ⟨RB, -, hRB⟩ := exists_radius hBc hBne
  obtain ⟨RD, -, hRD⟩ := exists_radius hDc hDne
  obtain ⟨RB', -, hRB'⟩ := exists_radius hB'c hB'ne
  obtain ⟨RD', -, hRD'⟩ := exists_radius hD'c hD'ne
  set dh : ℝ → ℝ := fun ψ => supportFn K' ψ - supportFn K ψ with hdh
  set da : ℝ → ℝ := fun t => supportFn K' (al θ t) - supportFn K (al θ t) with hda
  set db : ℝ → ℝ := fun t => supportFn K' (be t) - supportFn K (be t) with hdb
  set dp : ℝ → ℝ := fun t => supportFn B' (al θ t + π) - supportFn B (al θ t + π) with hdp
  set dr : ℝ → ℝ := fun t => supportFn D' (be t + π) - supportFn D (be t + π) with hdr
  obtain ⟨mdh, bdh⟩ := dh_bounds hKc hKne hK'c hK'ne hR hR' id continuous_id
  obtain ⟨mda, bda⟩ := dh_bounds hKc hKne hK'c hK'ne hR hR' (al θ) (by unfold al; fun_prop)
  obtain ⟨mdb, bdb⟩ := dh_bounds hKc hKne hK'c hK'ne hR hR' be (by unfold be; fun_prop)
  obtain ⟨mdp, bdp⟩ := dh_bounds hBc hBne hB'c hB'ne hRB hRB' (fun t => al θ t + π)
    (by unfold al; fun_prop)
  obtain ⟨mdr, bdr⟩ := dh_bounds hDc hDne hD'c hD'ne hRD hRD' (fun t => be t + π)
    (by unfold be; fun_prop)
  have mG := measurable_capArmG hKc hKne θ
  have mF := measurable_capArmF hKc hKne θ
  have bG := abs_capArmG_le hsθ hKc hKne hR
  have bF := abs_capArmF_le hsθ hKc hKne hR
  have : IsFiniteMeasure (sigAl θ K) := isFiniteMeasure_map_sub_restrict hKc hKne _ _ _
  have : IsFiniteMeasure (sigBe θ K) := isFiniteMeasure_map_sub_restrict hKc hKne _ _ _
  have : IsFiniteMeasure (brSigB θ φ B) := by
    rw [brSigB_eq]; exact isFiniteMeasure_map_sub_restrict hBc hBne _ _ _
  have : IsFiniteMeasure (cor966SigD χ D) := by
    have e : cor966SigD χ D =
        ((sigmaK D).map (fun ψ => ψ - (π + π / 2))).restrict (Ioo 0 χ) := by
      unfold cor966SigD
      congr 2
      funext ψ; ring
    rw [e]; exact isFiniteMeasure_map_sub_restrict hDc hDne _ _ _
  have hfinK : ∀ a b : ℝ, IsFiniteMeasure ((sigmaK K).restrict (Ioo a b)) := fun a b =>
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (sigmaK_Ioc_ne_top hKc hKne a b)
      (measure_mono Ioo_subset_Ioc_self))
  -- Step 1: the cap integral splits into the two arcs (the top support is fixed)
  have hα : ∫ t, da t ∂(sigAl θ K) = ∫ ψ in Ioo (π / 2 - θ) (π / 2), dh ψ ∂(sigmaK K) := by
    unfold sigAl
    rw [integral_map_sub_restrict]
    have e1 : (0 : ℝ) + (π / 2 - θ) = π / 2 - θ := by ring
    have e2 : θ + (π / 2 - θ) = π / 2 := by ring
    rw [e1, e2]
    congr 1
    funext ψ
    simp only [hda, hdh, al, sub_add_cancel]
  have hβ : ∫ t, db t ∂(sigBe θ K) = ∫ ψ in Ioo (π / 2) (θ + π / 2), dh ψ ∂(sigmaK K) := by
    unfold sigBe
    rw [integral_map_sub_restrict, zero_add]
    congr 1
    funext ψ
    simp only [hdb, hdh, be, sub_add_cancel]
  have htop : dh (π / 2) = 0 := by
    simp only [hdh, hKtop, hK'top, sub_self]
  have hcap : ∫ ψ in Icc (al θ 0) (be θ), dh ψ ∂(sigmaK K) =
      (∫ t, da t ∂(sigAl θ K)) + ∫ t, db t ∂(sigBe θ K) := by
    rw [hα, hβ]
    have hae : Icc (al θ 0) (be θ) =ᵐ[sigmaK K] Ioo (al θ 0) (be θ) :=
      (Ioo_ae_eq_Icc' hC.noAtom_left hC.noAtom_right).symm
    rw [setIntegral_congr_set hae, al_zero, show be θ = θ + π / 2 by simp [be]]
    have h1 : π / 2 - θ < π / 2 := by linarith
    have h2 : π / 2 < θ + π / 2 := by linarith
    have hint : ∀ a b : ℝ, IntegrableOn dh (Ioo a b) (sigmaK K) := fun a b => by
      have := hfinK a b
      exact integrable_of_abs_le mdh _ bdh
    have hint1 : IntegrableOn dh {π / 2} (sigmaK K) := by
      have : IsFiniteMeasure ((sigmaK K).restrict {π / 2}) :=
        isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
          (sigmaK_Ioc_ne_top hKc hKne (π / 2 - 1) (π / 2))
          (measure_mono (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)))
      exact integrable_of_abs_le mdh _ bdh
    have hIco : IntegrableOn dh (Ico (π / 2) (θ + π / 2)) (sigmaK K) := by
      rw [← Ioo_insert_left h2, insert_eq]; exact hint1.union (hint _ _)
    have hd1 : Disjoint (Ioo (π / 2 - θ) (π / 2)) (Ico (π / 2) (θ + π / 2)) := by
      rw [Set.disjoint_left]
      rintro x ⟨-, hx⟩ hx'
      linarith [hx'.1]
    have hd2 : Disjoint ({π / 2} : Set ℝ) (Ioo (π / 2) (θ + π / 2)) := by
      rw [disjoint_singleton_left]; exact fun h => lt_irrefl _ h.1
    rw [← Ioo_union_Ico_eq_Ioo h1 h2.le, setIntegral_union hd1 measurableSet_Ico (hint _ _) hIco,
      ← Ioo_insert_left h2, insert_eq, setIntegral_union hd2 measurableSet_Ioo hint1 (hint _ _),
      integral_singleton, htop, smul_zero, zero_add]
  -- Step 2: the balance (9.5)
  have hbα := integral_balance (ν := sigAl θ K) (ν' := brSigB θ φ B) mG bG mda bda (φ + χ) φ
    (by rw [← cor966Core_eq, ← cor966Core_eq]; exact hC.balance_al)
  have hbβ := integral_balance (ν := sigBe θ K) (ν' := cor966SigD χ D) mF bF mdb bdb (φ + χ) φ
    (by rw [← cor966Core_eq, ← cor966Core_eq]; exact hC.balance_be)
  rw [add_sub_cancel_left] at hbα hbβ
  -- Step 3: the core integral
  have hcore : (∫ t in φ..χ, (capArmG θ K t * da t + capArmF θ K t * db t)) =
      (∫ t in Icc φ χ, capArmG θ K t * da t) + ∫ t in Icc φ χ, capArmF θ K t * db t := by
    rw [intervalIntegral.integral_of_le hφχ.le, ← integral_Icc_eq_integral_Ioc]
    refine integral_add ?_ ?_
    · exact integrable_of_abs_le (mG.mul mda) _ fun t => by
        rw [abs_mul]; exact mul_le_mul (bG t) (bda t) (abs_nonneg _) ((abs_nonneg _).trans (bG t))
    · exact integrable_of_abs_le (mF.mul mdb) _ fun t => by
        rw [abs_mul]; exact mul_le_mul (bF t) (bdb t) (abs_nonneg _) ((abs_nonneg _).trans (bF t))
  -- Step 4: the tails
  have hB : (∫ t, da t ∂(brSigB θ φ B)) + ∫ t, dp t ∂(brSigB θ φ B) ≤ 0 := by
    rw [← integral_add (integrable_of_abs_le mda _ bda) (integrable_of_abs_le mdp _ bdp)]
    refine integral_nonpos_of_ae ?_
    have hmem : ∀ᵐ t ∂(brSigB θ φ B), t ∈ Ioo φ θ := by
      unfold brSigB; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem, hC.contactB] with t ht hc
    have hw := hwB t ht
    show supportFn K' (al θ t) - supportFn K (al θ t) +
      (supportFn B' (al θ t + π) - supportFn B (al θ t + π)) ≤ 0
    linarith
  have hD : (∫ t, db t ∂(cor966SigD χ D)) + ∫ t, dr t ∂(cor966SigD χ D) ≤ 0 := by
    rw [← integral_add (integrable_of_abs_le mdb _ bdb) (integrable_of_abs_le mdr _ bdr)]
    refine integral_nonpos_of_ae ?_
    have hmem : ∀ᵐ t ∂(cor966SigD χ D), t ∈ Ioo 0 χ := by
      unfold cor966SigD; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem, hC.contactD] with t ht hc
    have hw := hwD t ht
    show supportFn K' (be t) - supportFn K (be t) +
      (supportFn D' (be t + π) - supportFn D (be t + π)) ≤ 0
    linarith
  have hfv : cor966FirstVar θ φ χ K B D K' B' D' =
      (∫ ψ in Icc (al θ 0) (be θ), dh ψ ∂(sigmaK K)) -
        (∫ t in φ..χ, (capArmG θ K t * da t + capArmF θ K t * db t)) +
        (∫ t, dp t ∂(brSigB θ φ B)) + ∫ t, dr t ∂(cor966SigD χ D) := rfl
  rw [hfv, hcap, hcore, hbα, hbβ]
  linarith

/-- **Corollary 9.6.6** on the obtuse triples `L_θ(φ, χ)` of Definition 19.2.1, any cuts
`0 < φ < χ < θ`, `π/2 < θ < π`: at a triple satisfying the balance hypotheses, the first
variation toward any triple of `L_θ(φ, χ)` is nonpositive. -/
theorem cor966_triplesI (hφ0 : 0 < φ) (hφχ : φ < χ) (hχθ : χ < θ) (hθ : θ < π)
    (hP : Obtuse.PatternI.InTriplesI θ φ χ K B D) (hC : Cor966Balance θ φ χ K B D)
    (hP' : Obtuse.PatternI.InTriplesI θ φ χ K' B' D') :
    cor966FirstVar θ φ χ K B D K' B' D' ≤ 0 :=
  cor966 hφ0 hφχ hχθ hθ hP.cap.isCompact hP.cap.nonempty hP.cap.supp_top hP.body_B.isCompact
    hP.body_B.nonempty hP.body_D.isCompact hP.body_D.nonempty hC hP'.cap.isCompact
    hP'.cap.nonempty hP'.cap.supp_top hP'.body_B.isCompact hP'.body_B.nonempty
    hP'.body_D.isCompact hP'.body_D.nonempty (fun t ht => hP'.wallB t (Ioo_subset_Icc_self ht))
    (fun t ht => hP'.wallD t (Ioo_subset_Icc_self ht))

/-- **Corollary 9.6.6** on the acute triples `L_θ` of Definition 9.4.6 (`χ = θ − φ`,
`0 < θ ≤ π/2`, `0 < φ < θ/2`). -/
theorem cor966_triples (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hT : InTriples θ φ K B D) (hC : Cor966Balance θ φ (θ - φ) K B D)
    (hT' : InTriples θ φ K' B' D') :
    cor966FirstVar θ φ (θ - φ) K B D K' B' D' ≤ 0 := by
  have hpi := pi_pos
  have hK := hT.injCap.isCap
  have hK' := hT'.injCap.isCap
  exact cor966 hφ0 (by linarith) (by linarith) (by linarith) hK.isCompact hK.nonempty
    hK.supp_top hT.body_B.isCompact hT.body_B.nonempty hT.body_D.isCompact hT.body_D.nonempty hC
    hK'.isCompact hK'.nonempty hK'.supp_top hT'.body_B.isCompact hT'.body_B.nonempty
    hT'.body_D.isCompact hT'.body_D.nonempty (fun t ht => hT'.wallB t (Ioo_subset_Icc_self ht))
    (fun t ht => hT'.wallD t (Ioo_subset_Icc_self ht))

end AngledSofa.Paper
