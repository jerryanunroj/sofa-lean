import SofaProof.Paper.Ch19_L1933

/-!
# Lemma 19.3.4 and Corollary 19.3.5 at the printed reference triple `(K*, B*, D*)`

Let `π/2 < θ ≤ θ_c`, `K* = K_{G_θ}`, with the cuts `φ = φ_G`, `χ = θ − φ_G` of Lemma 19.3.3, and
`B* = conv(E_B([θ − ψ_G, θ]) ∪ {V_R})`, `D*` its mirror image (`Ch19L1933.BstarConv`,
`Ch19L1933.DstarConv`), the bodies printed before Lemma 19.3.3.

## Main statements

* `lemma_19_3_4`: **Lemma 19.3.4** at `(K*, B*, D*)`: for every triple of `L_θ` the derivative of
  `Q_θ` from `(K*, B*, D*)` toward it exists and is nonpositive (and `Lem1934 θ B* D*`).
* `corollary_19_3_5`: **Corollary 19.3.5**: for `m ∈ [φ, χ]`, `Q_θ ≤ Q^pen_m ≤ G(θ)` on `L_θ`,
  with equality at `(K*, B*, D*)`, and the two functionals have exactly the same maximizers on
  `L_θ` (namely the triples with value `G(θ)`).

## Proof

The repository proves Lemma 19.3.4 for the larger tail bodies `B_{K*}`, `D_{K*}` (`lem1934_of`
with `RefTails`). Lemma 19.3.4 at `(K*, B*, D*)` follows from the same `lem1934_of` once the tail
length measures and contacts (`TailLength`) are transferred from `B_{K*}` to `B*`: by
`Ch19L1933`, `B* ⊆ B_{K*}`, the two bodies have the same support values on the normals
`α(t) + π`, `t ∈ [φ, θ]`, and `v⁺_{B_{K*}} ∈ B*` there, so their surface area measures agree on
`(α(φ) + π, 3π/2)` (`sigmaK_restrict_eq_of_sub`); hence `σ̆_{B*} = σ̆_{B_{K*}}`
(`brSigB_eq_of_restrict`). The same holds for `D*`. Corollary 19.3.5 is then `cor1935_of` at the
reference triple `(K*, B*, D*)` (`refTriple_of` with Lemmas 19.3.3 and 19.3.4), and the equality
at `(K*, B*, D*)` holds because the reference arms are nonnegative on the core
(Lemma 19.3.3(a)), so the penalty vanishes there.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19L1934P

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open AngledSofa.Obtuse.PatternI.Ch19P1932 AngledSofa.Obtuse.PatternI.Ch19L1933
open AngledSofa.Obtuse.PatternI.C2076 (VR VL)
open scoped RealInnerProductSpace Interval

/-! ## Surface area measures of a body and a sub-body on a range of normals -/

/-- If `B' ⊆ B` are compact, have the same support values on `(a, b)` and `v⁺_B(ψ) ∈ B'` for
`ψ ∈ (a, b)`, then `σ_{B'}` and `σ_B` agree on `(a, b)`. -/
theorem sigmaK_restrict_eq_of_sub {B B' : Set ℝ²} (hB : IsCompact B) (hB' : IsCompact B')
    (hne' : B'.Nonempty) (hsub : B' ⊆ B) {a b : ℝ}
    (hh : ∀ ψ ∈ Ioo a b, supportFn B' ψ = supportFn B ψ)
    (hv : ∀ ψ ∈ Ioo a b, vtxP B ψ ∈ B') :
    (sigmaK B').restrict (Ioo a b) = (sigmaK B).restrict (Ioo a b) := by
  have hne : B.Nonempty := hne'.mono hsub
  refine restrict_Ioo_eq_of_Ioc fun x y hx hxy hy => ?_
  rw [sigmaK_Ioc hB' hne', sigmaK_Ioc hB hne, arcFn_sub hB' hne', arcFn_sub hB hne,
    vtxP_eq_of_sub hB hB' hne' hsub (hh x ⟨hx, hxy.trans hy⟩) (hv x ⟨hx, hxy.trans hy⟩),
    vtxP_eq_of_sub hB hB' hne' hsub (hh y ⟨hx.trans hxy, hy⟩) (hv y ⟨hx.trans hxy, hy⟩)]
  congr 2
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hxy.le] at hz
  exact hh z ⟨hx.trans_le hz.1, hz.2.trans_lt hy⟩

/-- `σ̆_B` (on `(φ, θ)`) only depends on `σ_B` on `(α(φ) + π, 3π/2)`. -/
theorem brSigB_eq_of_restrict {θ φ : ℝ} {B B' : Set ℝ²}
    (h : (sigmaK B').restrict (Ioo (al θ φ + π) (3 * π / 2)) =
      (sigmaK B).restrict (Ioo (al θ φ + π) (3 * π / 2))) :
    brSigB θ φ B' = brSigB θ φ B := by
  have hm : Measurable fun ψ : ℝ => ψ - π - (π / 2 - θ) := by fun_prop
  have hpre : (fun ψ : ℝ => ψ - π - (π / 2 - θ)) ⁻¹' Ioo φ θ =
      Ioo (al θ φ + π) (3 * π / 2) := by
    ext x
    simp only [mem_preimage, mem_Ioo, al]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold brSigB
  rw [Measure.restrict_map hm measurableSet_Ioo, Measure.restrict_map hm measurableSet_Ioo, hpre,
    h]

/-- `σ̆_D` (on `(0, θ − φ)`) only depends on `σ_D` on `(3π/2, β(θ − φ) + π)`. -/
theorem brSigD_eq_of_restrict {θ φ : ℝ} {D D' : Set ℝ²}
    (h : (sigmaK D').restrict (Ioo (3 * π / 2) (be (θ - φ) + π)) =
      (sigmaK D).restrict (Ioo (3 * π / 2) (be (θ - φ) + π))) :
    brSigD θ φ D' = brSigD θ φ D := by
  have hm : Measurable fun ψ : ℝ => ψ - π - π / 2 := by fun_prop
  have hpre : (fun ψ : ℝ => ψ - π - π / 2) ⁻¹' Ioo 0 (θ - φ) =
      Ioo (3 * π / 2) (be (θ - φ) + π) := by
    ext x
    simp only [mem_preimage, mem_Ioo, be]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold brSigD
  rw [Measure.restrict_map hm measurableSet_Ioo, Measure.restrict_map hm measurableSet_Ioo, hpre,
    h]

/-! ## The tail length measures of `B*`, `D*` -/

namespace TailD

variable {θ φ ψ : ℝ} {f ρ : ℝ → ℝ} {E : Set ℝ} (H : TailD θ φ ψ f ρ E)
include H

set_option linter.unusedSectionVars false

local notation "𝒦" => capOf θ (sofaOfArm θ f)

local notation "𝔇" => Dcut θ φ (capOf θ (sofaOfArm θ f))

local notation "𝔅" => Bcut θ φ (capOf θ (sofaOfArm θ f))

local notation "𝔅'" => convexHull ℝ (insert (VR 𝒦) (tailPtB θ 𝒦 '' Icc (θ - ψ) θ))

local notation "𝔇'" => convexHull ℝ (insert (VL 𝒦) (tailPtD 𝒦 '' Icc 0 ψ))

theorem brSigB_B' : brSigB θ φ 𝔅' = brSigB θ φ 𝔅 := by
  refine brSigB_eq_of_restrict (sigmaK_restrict_eq_of_sub H.isCompact_Bcut
    (Ch19L1933.TailD.isCompact_B' H) (Ch19L1933.TailD.nonempty_B' H) (Ch19L1933.TailD.B'_sub H)
    (fun ψ' hψ' => ?_) (fun ψ' hψ' => ?_)) <;> obtain ⟨t, ht, rfl⟩ := al_pi_of_mem hψ'
  · exact Ch19L1933.TailD.supportFn_B' H (Ioo_subset_Icc_self ht)
  · rw [H.vtxP_Bcut ht]
    exact Ch19L1933.TailD.EB_mem_B' H ⟨le_max_right _ _, max_le ht.2.le (by linarith [H.hψ0])⟩

theorem brSigD_D' : brSigD θ φ 𝔇' = brSigD θ φ 𝔇 := by
  refine brSigD_eq_of_restrict (sigmaK_restrict_eq_of_sub H.isCompact_Dcut
    (Ch19L1933.TailD.isCompact_D' H) (Ch19L1933.TailD.nonempty_D' H) (Ch19L1933.TailD.D'_sub H)
    (fun ψ' hψ' => ?_) (fun ψ' hψ' => ?_)) <;> obtain ⟨t, ht, rfl⟩ := be_pi_of_mem hψ'
  · exact Ch19L1933.TailD.supportFn_D' H (Ioo_subset_Icc_self ht)
  · rw [H.vtxP_Dcut ht]
    exact Ch19L1933.TailD.ED_mem_D' H ⟨le_min ht.1.le H.hψ0.le, min_le_right _ _⟩

end TailD

/-- The tail length measures and contacts used in the proof of **Lemma 19.3.4** hold for the
printed bodies `B* = conv(E_B([T, θ]) ∪ {V_R})` and `D*`: the length measure of the right tail of
`B*` is `(1 − ρ_α) 1_{[T, θ]} dt`, concentrated where the wall constraint is tight, and mirror for
`D*`. -/
theorem tailLength_starConv {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    TailLength θ (psiG θ) (BstarConv θ) (DstarConv θ) := by
  have T := (refTails_holds Ch21.po Ch21.valid Ch21.sigma θ h0 hc).tails
  obtain ⟨f, ρ, E, G⟩ := tailG_exists h0 hc
  have H := G.tail
  have hψχ := H.hψχ
  have eB : brSigB θ (phiG θ) (BstarConv θ) = brSigB θ (phiG θ) (Bstar θ) := by
    unfold BstarConv; simp only [Bstar]; rw [G.kstar]; exact TailD.brSigB_B' H
  have eD : brSigD θ (phiG θ) (DstarConv θ) = brSigD θ (phiG θ) (Dstar θ) := by
    unfold DstarConv; simp only [Dstar]; rw [G.kstar]; exact TailD.brSigD_D' H
  have sB : ∀ t ∈ Icc (θ - psiG θ) θ,
      supportFn (BstarConv θ) (al θ t + π) = supportFn (Bstar θ) (al θ t + π) := by
    intro t ht
    unfold BstarConv; simp only [Bstar]; rw [G.kstar]
    exact Ch19L1933.TailD.supportFn_B' H ⟨by linarith [ht.1], ht.2⟩
  have sD : ∀ t ∈ Icc 0 (psiG θ),
      supportFn (DstarConv θ) (be t + π) = supportFn (Dstar θ) (be t + π) := by
    intro t ht
    unfold DstarConv; simp only [Dstar]; rw [G.kstar]
    exact Ch19L1933.TailD.supportFn_D' H ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨by rw [eB]; exact T.sigB, by rw [eD]; exact T.sigD, fun t ht => ?_, fun t ht => ?_⟩
  · rw [sB t ht]; exact T.contactB t ht
  · rw [sD t ht]; exact T.contactD t ht

/-! ## Lemma 19.3.4 -/

/-- **Lemma 19.3.4** (first variation at the reference triple). Let `π/2 < θ ≤ θ_c`, with the
cuts `φ = φ_G`, `χ = θ − φ_G` and the reference triple `(K*, B*, D*)` of Lemma 19.3.3
(`B* = conv(E_B([θ − ψ_G, θ]) ∪ {V_R})`, `D*` its mirror image). For every triple
`(K, B, D) ∈ L_θ`, the derivative of `Q_θ` along the Minkowski segment from `(K*, B*, D*)`
toward `(K, B, D)` exists (as a right derivative at `0` within `[0, 1]`) and is nonpositive.
The second conjunct is `Lem1934 θ B* D*`: every such derivative is nonpositive. -/
theorem lemma_19_3_4 {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    (∀ K B D : Set ℝ², InTriplesI θ (phiG θ) (θ - phiG θ) K B D → ∃ d : ℝ,
      HasDerivWithinAt (fun l => QθI θ (phiG θ) (θ - phiG θ) (mix l (Kstar θ) K)
        (mix l (BstarConv θ) B) (mix l (DstarConv θ) D)) d (Icc 0 1) 0 ∧ d ≤ 0) ∧
    Lem1934 θ (BstarConv θ) (DstarConv θ) := by
  obtain ⟨-, -, c⟩ := lemma_19_3_3 h0 hc
  obtain ⟨hπ, -, -, -, -, hle⟩ := lem1933a_holds Ch21.po Ch21.valid Ch21.sigma h0 hc
  have h34 : Lem1934 θ (BstarConv θ) (DstarConv θ) :=
    lem1934_of h0 hπ (prop1932_holds Ch21.po Ch21.valid Ch21.sigma θ h0 hc) c.1 c.2.1 c.2.2.1
      hle (tailLength_starConv h0 hc)
  refine ⟨fun K B D hP => ?_, h34⟩
  have hd := hasDerivWithinAt_QθI_mix h0 hπ c.1 hP
  exact ⟨_, hd, h34 K B D hP _ hd⟩

/-- The reference triple `(K*, B*, D*)` with the printed `B*`, `D*`. -/
theorem refTriple_starConv {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    RefTriple θ (phiG θ) (BstarConv θ) (DstarConv θ) := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, -, c1, c2, c3, c4⟩ := lemma_19_3_3 h0 hc
  exact refTriple_of (ψ := psiG θ) ⟨a1, a2, a3, a4, a5, c1, c2, c3, c4⟩
    (lemma_19_3_4 h0 hc).2

/-! ## Corollary 19.3.5 -/

/-- The triples `L_θ(φ, χ)` of Definition 19.2.1, as a set of triples `(K, B, D)`. -/
def triplesL (θ φ χ : ℝ) : Set (Set ℝ² × Set ℝ² × Set ℝ²) :=
  {P | InTriplesI θ φ χ P.1 P.2.1 P.2.2}

/-- **Corollary 19.3.5** (`Q^pen_m ≤ G`). Let `π/2 < θ ≤ θ_c`, `φ = φ_G`, `χ = θ − φ_G` and
`m ∈ [φ, χ]`. Then

* `Q_θ ≤ Q^pen_m ≤ G(θ)` on `L_θ`;
* with equality at `(K*, B*, D*)` (`B* = conv(E_B([θ − ψ_G, θ]) ∪ {V_R})`, `D*` its mirror
  image): `Q_θ(K*, B*, D*) = Q^pen_m(K*, B*, D*) = G(θ)`, so `(K*, B*, D*)` maximizes both
  functionals on `L_θ`;
* the two functionals have exactly the same maximizers on `L_θ`: for `P ∈ L_θ`, `P` maximizes
  `Q_θ` on `L_θ` iff it maximizes `Q^pen_m` on `L_θ`, iff `Q_θ(P) = G(θ)`, iff
  `Q^pen_m(P) = G(θ)`. -/
theorem corollary_19_3_5 {θ m : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc)
    (hm : m ∈ Icc (phiG θ) (θ - phiG θ)) :
    (∀ K B D : Set ℝ², InTriplesI θ (phiG θ) (θ - phiG θ) K B D →
      QθI θ (phiG θ) (θ - phiG θ) K B D ≤ Qpen θ (phiG θ) (θ - phiG θ) m K B D ∧
        Qpen θ (phiG θ) (θ - phiG θ) m K B D ≤ Gval θ) ∧
    (QθI θ (phiG θ) (θ - phiG θ) (Kstar θ) (BstarConv θ) (DstarConv θ) = Gval θ ∧
      Qpen θ (phiG θ) (θ - phiG θ) m (Kstar θ) (BstarConv θ) (DstarConv θ) = Gval θ ∧
      IsMaxOn (fun P : Set ℝ² × Set ℝ² × Set ℝ² => QθI θ (phiG θ) (θ - phiG θ) P.1 P.2.1 P.2.2)
        (triplesL θ (phiG θ) (θ - phiG θ)) (Kstar θ, BstarConv θ, DstarConv θ) ∧
      IsMaxOn (fun P : Set ℝ² × Set ℝ² × Set ℝ² => Qpen θ (phiG θ) (θ - phiG θ) m P.1 P.2.1 P.2.2)
        (triplesL θ (phiG θ) (θ - phiG θ)) (Kstar θ, BstarConv θ, DstarConv θ)) ∧
    (∀ P ∈ triplesL θ (phiG θ) (θ - phiG θ),
      (IsMaxOn (fun P : Set ℝ² × Set ℝ² × Set ℝ² => QθI θ (phiG θ) (θ - phiG θ) P.1 P.2.1 P.2.2)
          (triplesL θ (phiG θ) (θ - phiG θ)) P ↔
        IsMaxOn (fun P : Set ℝ² × Set ℝ² × Set ℝ² =>
            Qpen θ (phiG θ) (θ - phiG θ) m P.1 P.2.1 P.2.2)
          (triplesL θ (phiG θ) (θ - phiG θ)) P) ∧
      (IsMaxOn (fun P : Set ℝ² × Set ℝ² × Set ℝ² => QθI θ (phiG θ) (θ - phiG θ) P.1 P.2.1 P.2.2)
          (triplesL θ (phiG θ) (θ - phiG θ)) P ↔
        QθI θ (phiG θ) (θ - phiG θ) P.1 P.2.1 P.2.2 = Gval θ) ∧
      (QθI θ (phiG θ) (θ - phiG θ) P.1 P.2.1 P.2.2 = Gval θ ↔
        Qpen θ (phiG θ) (θ - phiG θ) m P.1 P.2.1 P.2.2 = Gval θ)) := by
  obtain ⟨⟨a1, a2, -, -, -⟩, -, c1, -, -, c4⟩ := lemma_19_3_3 h0 hc
  obtain ⟨hπ, -⟩ := lem1933a_holds Ch21.po Ch21.valid Ch21.sigma h0 hc
  have h32 := prop1932_holds Ch21.po Ch21.valid Ch21.sigma θ h0 hc
  have C := cor1935_of h0 hπ h32.phi_pos h32.phi_lt (refTriple_starConv h0 hc) m hm
  set φ := phiG θ
  set L := triplesL θ φ (θ - φ)
  -- the penalty vanishes at the reference triple
  have zF : ∫ t in φ..m, max (-armF θ (Kstar θ) t) 0 ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hm.1] at ht
    simp only
    rw [max_eq_right (by linarith [a1 t ⟨ht.1, ht.2.trans hm.2⟩])]
    ring
  have zG : ∫ t in m..(θ - φ), max (-armG θ (Kstar θ) t) 0 ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hm.2] at ht
    simp only
    rw [max_eq_right (by linarith [a2 t ⟨hm.1.trans ht.1, ht.2⟩])]
    ring
  have hpen : Qpen θ φ (θ - φ) m (Kstar θ) (BstarConv θ) (DstarConv θ) = Gval θ := by
    unfold Qpen; rw [zF, zG, c4]; ring
  have hQle : ∀ P ∈ L, QθI θ φ (θ - φ) P.1 P.2.1 P.2.2 ≤ Gval θ := fun P hP =>
    (C _ _ _ hP).1.trans (C _ _ _ hP).2.1
  have hPle : ∀ P ∈ L, Qpen θ φ (θ - φ) m P.1 P.2.1 P.2.2 ≤ Gval θ := fun P hP =>
    (C _ _ _ hP).2.1
  have hR : ((Kstar θ, BstarConv θ, DstarConv θ) : Set ℝ² × Set ℝ² × Set ℝ²) ∈ L := c1
  -- maximizers are exactly the triples with value `G(θ)`
  have mQ : ∀ P ∈ L, (IsMaxOn (fun P : Set ℝ² × Set ℝ² × Set ℝ² =>
      QθI θ φ (θ - φ) P.1 P.2.1 P.2.2) L P ↔ QθI θ φ (θ - φ) P.1 P.2.1 P.2.2 = Gval θ) := by
    intro P hP
    constructor
    · intro h
      have h' : QθI θ φ (θ - φ) (Kstar θ) (BstarConv θ) (DstarConv θ) ≤
          QθI θ φ (θ - φ) P.1 P.2.1 P.2.2 := (isMaxOn_iff.1 h) (Kstar θ, BstarConv θ, DstarConv θ) hR
      linarith [hQle P hP]
    · intro h
      refine isMaxOn_iff.2 fun P' hP' => ?_
      have h' := hQle P' hP'
      linarith
  have mP : ∀ P ∈ L, (IsMaxOn (fun P : Set ℝ² × Set ℝ² × Set ℝ² =>
      Qpen θ φ (θ - φ) m P.1 P.2.1 P.2.2) L P ↔
        Qpen θ φ (θ - φ) m P.1 P.2.1 P.2.2 = Gval θ) := by
    intro P hP
    constructor
    · intro h
      have h' : Qpen θ φ (θ - φ) m (Kstar θ) (BstarConv θ) (DstarConv θ) ≤
          Qpen θ φ (θ - φ) m P.1 P.2.1 P.2.2 := (isMaxOn_iff.1 h) (Kstar θ, BstarConv θ, DstarConv θ) hR
      linarith [hPle P hP]
    · intro h
      refine isMaxOn_iff.2 fun P' hP' => ?_
      have h' := hPle P' hP'
      linarith
  have eQP : ∀ P ∈ L, (QθI θ φ (θ - φ) P.1 P.2.1 P.2.2 = Gval θ ↔
      Qpen θ φ (θ - φ) m P.1 P.2.1 P.2.2 = Gval θ) := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := C _ _ _ hP
    exact ⟨fun h => by linarith, h3⟩
  refine ⟨fun K B D hP => ⟨(C K B D hP).1, (C K B D hP).2.1⟩,
    ⟨c4, hpen, (mQ _ hR).2 c4, (mP _ hR).2 hpen⟩, fun P hP => ⟨?_, mQ P hP, eQP P hP⟩⟩
  rw [mQ P hP, mP P hP, eQP P hP]

end AngledSofa.Obtuse.PatternI.Ch19L1934P
