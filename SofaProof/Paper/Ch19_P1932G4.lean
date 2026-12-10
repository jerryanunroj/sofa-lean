import SofaProof.Paper.Ch19_P1932
import SofaProof.Paper.Ch13_P1335J
import SofaProof.Obtuse.PatternI.W2092GFive
import SofaProof.Obtuse.PatternI.W2092GThree

/-!
# Proposition 19.3.2 (G4): the niche of `K*` above the floor

Let `π/2 < θ ≤ θ_c`, `K* = K_{G_θ}` (`Kstar θ`) with datum `(φ_G, ψ_G)` (`phiG θ`, `psiG θ`) and
`I_G = [φ_G, θ − φ_G]`. The region part of (G4) states that `N(K*) ∩ {p₂ > 0}` lies in `K*` and is
the open region bounded by `E_D|_{[0, ψ_G]}`, `q|_{I_G}`, `E_B|_{[θ − ψ_G, θ]}` and the floor.
(The other parts of Proposition 19.3.2, including the area identity of (G4), are in
`Ch19_P1932.lean`.)

## Main statements

* `nicheRegion θ K φ ψ`: the open region bounded by the left arc `arcL = E_D([0, ψ]) ∪ q([θ/2, θ − φ])`,
  the right arc `arcR = q([φ, θ/2]) ∪ E_B([θ − ψ, θ])` and the floor: the points `p` with `p₂ > 0`
  that lie strictly between a point of `arcL` and a point of `arcR` at the height `p₂`. Here `E_D`,
  `E_B` and `q` are the tail points and inner corners of the cap `K` (`tailPtD`, `tailPtB`,
  `innerC`), so the statement is about `K*` itself.
* `proposition_19_3_2_G4`: **Proposition 19.3.2 (G4)**, the region part.
  `N(K*) ∩ {p₂ > 0} ⊆ K*` and `N(K*) ∩ {p₂ > 0} = nicheRegion θ K* φ_G ψ_G`. Also, for the arm
  `f` of `G_θ`, the left arc is a graph over the height (`P1335.HeightGraph`), the arcs are the
  curves of the construction (`setL`, `setR`), and the region is the open niche `P1335.nicheO` of
  Definition 13.3.4 (height by height).
* `region_eq`: for any arm with a `HeightGraph` and the joins, the region between the two halves of
  `Σ` above the floor is `P1335.nicheO`. `mem_setL`, `mem_setR`: the halves of `Σ` are the graphs
  `x = σ_L(y)` and `x = M − σ_L(y)` over `0 ≤ y ≤ H`.

## Proof

The paper's proof is "(G4) is the swept-niche identity in Section 16.5.1". `K* ∖ N(K*) = G_θ` and
the wedges of `K*` are the wedges of the construction (`ArmFacts.nicheI_capOf_eq`,
`ArmFacts.nicheI_eq`), so `N(K*)` is the union of the wedges `W(t)`, `t ∈ [0, θ]`. The swept
niche identity says that above the floor this union is the open niche:

* five-phase family (`π/2 < θ < θ₂`): Lemma 8.5.5 as `ObtuseMono.SliceHyp.wedgeSlice_eq_Ioo` (at
  each height `0 ≤ y < H` the union of the wedges is the open interval
  `(σ_L(y), M − σ_L(y))`) and `wedgeSlice_empty` (no wedge reaches `H = q₂(θ/2)`);
* three-phase family (`θ₂ ≤ θ ≤ θ_c`): `ThreeSofa.SweptNiche` (`ThreeSofa.sweptNiche_on'`), whose
  left boundary `Ln` is shown here to be `σ_L` (both are the inverse of the strictly monotone
  heights of `E_D` and of `q` on the right half of the core).

The niche lies in the cap since `σ_L(y)` is at least the left end of the slice of the cap
(`SliceHyp.capL_le_a`, `a_le_σL`; `ThreeSofa.Hyp.Lc_le_cx0`, `cx0_le_Ln`). Finally the height
description is turned into the description by the arcs: by `HeightGraph` and the joins
`E_D(ψ) = q(θ − φ)`, the left arc meets each height `0 ≤ y ≤ H` exactly at `(σ_L(y), y)`, the
right arc (the mirror image, `E_B(t) = σ E_D(θ − t)`) exactly at `(M − σ_L(y), y)`, the arcs lie at
heights `≤ H`, and they meet at `q(θ/2) = (M/2, H)`.

## Scope

"Bounded by" is made precise as `nicheRegion` (strictly between the two arcs at each height, above
the floor); `P1335.nicheO` is the same set. The identification of this set with the interior of
the Jordan curve `Σ ∪ b` (`insideOf`, `Ch13_P1335J.lean`) is not derived here: it needs the
hypotheses `P1335.Hyp` (a balanced datum with (N1), (N2)), which are not established for the arms
of `G_θ` in this repository.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19P1932G4

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open AngledSofa.FiveSofa (aval bval InCap InWedge Q1 Q2 ED1 ED2 EB1 EB2 Mid)
open AngledSofa.FiveSofa.SigmaData (σL xD xQ)
open AngledSofa.Obtuse.PatternI.Ch19P1932 (tailPtB tailPtD)

/-! ## The region bounded by the tails, the core and the floor -/

/-- The left boundary arc `E_D([0, ψ]) ∪ q([θ/2, θ − φ])` of a cap `K`. -/
def arcL (θ : ℝ) (K : Set ℝ²) (φ ψ : ℝ) : Set ℝ² :=
  tailPtD K '' Icc 0 ψ ∪ innerC θ K '' Icc (θ / 2) (θ - φ)

/-- The right boundary arc `q([φ, θ/2]) ∪ E_B([θ − ψ, θ])` of a cap `K`. -/
def arcR (θ : ℝ) (K : Set ℝ²) (φ ψ : ℝ) : Set ℝ² :=
  tailPtB θ K '' Icc (θ - ψ) θ ∪ innerC θ K '' Icc φ (θ / 2)

/-- **The open region bounded by `E_D|_{[0, ψ]}`, `q|_{[φ, θ − φ]}`, `E_B|_{[θ − ψ, θ]}` and the
floor**: the points strictly above the floor that lie, at their own height, strictly between a
point of the left arc and a point of the right arc. -/
def nicheRegion (θ : ℝ) (K : Set ℝ²) (φ ψ : ℝ) : Set ℝ² :=
  {p | 0 < p 1 ∧ ∃ l ∈ arcL θ K φ ψ, ∃ r ∈ arcR θ K φ ψ,
    l 1 = p 1 ∧ r 1 = p 1 ∧ l 0 < p 0 ∧ p 0 < r 0}

/-! ## The left and right halves of `Σ` as graphs over the height -/

section Graph

variable {θ φ ψ : ℝ} {f : ℝ → ℝ}

/-- The left half of `Σ` in the coordinates of the construction. -/
def setL (θ : ℝ) (f : ℝ → ℝ) (φ ψ : ℝ) : Set ℝ² :=
  (fun x => !₂[ED1 θ f x, ED2 θ f x]) '' Icc 0 ψ ∪
    (fun x => !₂[Q1 θ f x, Q2 θ f x]) '' Icc (θ / 2) (θ - φ)

/-- The right half of `Σ` in the coordinates of the construction. -/
def setR (θ : ℝ) (f : ℝ → ℝ) (φ ψ : ℝ) : Set ℝ² :=
  (fun x => !₂[EB1 θ f x, EB2 θ f x]) '' Icc (θ - ψ) θ ∪
    (fun x => !₂[Q1 θ f x, Q2 θ f x]) '' Icc φ (θ / 2)

theorem xD_spec' (hf : Continuous f) (hψ : 0 ≤ ψ) {y : ℝ} (hy : y ∈ Icc 0 (ED2 θ f ψ)) :
    xD θ f ψ y ∈ Icc 0 ψ ∧ ED2 θ f (xD θ f ψ y) = y := by
  have hex : ∃ x ∈ Icc 0 ψ, ED2 θ f x = y := by
    have := intermediate_value_Icc hψ (FiveSofa.continuous_ED2 (θ := θ) hf).continuousOn
    rw [FiveSofa.ED2_zero_gen] at this
    exact this hy
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem xQ_spec' (hf : Continuous f) (hφ : θ / 2 ≤ θ - φ) (j2 : ED2 θ f ψ = Q2 θ f (θ - φ))
    {y : ℝ} (hy : y ∈ Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) :
    xQ θ f φ y ∈ Icc (θ / 2) (θ - φ) ∧ Q2 θ f (xQ θ f φ y) = y := by
  have hex : ∃ x ∈ Icc (θ / 2) (θ - φ), Q2 θ f x = y := by
    have := intermediate_value_Icc' hφ (FiveSofa.continuous_Q2 (θ := θ) hf).continuousOn
    rw [← j2] at this
    exact this hy
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem ED2_mem_le (hψ : 0 ≤ ψ) (HG : Ch13.P1335.HeightGraph θ φ ψ f) {x : ℝ}
    (hx : x ∈ Icc 0 ψ) : ED2 θ f x ∈ Icc 0 (ED2 θ f ψ) := by
  have h0 := HG.1.monotoneOn ⟨le_rfl, hψ⟩ hx hx.1
  rw [FiveSofa.ED2_zero_gen] at h0
  exact ⟨h0, HG.1.monotoneOn hx ⟨hψ, le_rfl⟩ hx.2⟩

theorem Q2_mem_le (hφ : θ / 2 ≤ θ - φ) (HG : Ch13.P1335.HeightGraph θ φ ψ f)
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    Q2 θ f x ∈ Icc (ED2 θ f ψ) (Q2 θ f (θ / 2)) := by
  rw [j2]
  exact ⟨HG.2.antitoneOn hx ⟨hφ, le_rfl⟩ hx.2, HG.2.antitoneOn ⟨le_rfl, hφ⟩ hx hx.1⟩

theorem σL_ED' (hf : Continuous f) (hψ : 0 ≤ ψ) (HG : Ch13.P1335.HeightGraph θ φ ψ f) {x : ℝ}
    (hx : x ∈ Icc 0 ψ) : σL θ f φ ψ (ED2 θ f x) = ED1 θ f x := by
  have hm := ED2_mem_le hψ HG hx
  obtain ⟨h1, h2⟩ := xD_spec' hf hψ hm
  simp only [σL, if_pos hm.2]
  rw [HG.1.injOn h1 hx h2]

theorem σL_Q' (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (HG : Ch13.P1335.HeightGraph θ φ ψ f) (j1 : ED1 θ f ψ = Q1 θ f (θ - φ))
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    σL θ f φ ψ (Q2 θ f x) = Q1 θ f x := by
  have hm := Q2_mem_le hφ HG j2 hx
  by_cases hE : Q2 θ f x ≤ ED2 θ f ψ
  · have e : Q2 θ f x = Q2 θ f (θ - φ) := by rw [← j2]; exact le_antisymm hE hm.1
    have hxχ : x = θ - φ := HG.2.injOn hx ⟨hφ, le_rfl⟩ e
    rw [e, ← j2, σL_ED' hf hψ HG ⟨hψ, le_rfl⟩, j1, hxχ]
  · obtain ⟨h1, h2⟩ := xQ_spec' hf hφ j2 hm
    simp only [σL, if_neg hE]
    rw [HG.2.injOn h1 hx h2]

theorem σL_cases (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    (∃ x ∈ Icc 0 ψ, ED1 θ f x = σL θ f φ ψ y ∧ ED2 θ f x = y) ∨
      ∃ x ∈ Icc (θ / 2) (θ - φ), Q1 θ f x = σL θ f φ ψ y ∧ Q2 θ f x = y := by
  unfold σL
  split_ifs with h
  · obtain ⟨h1, h2⟩ := xD_spec' hf hψ ⟨hy.1, h⟩
    exact Or.inl ⟨_, h1, rfl, h2⟩
  · obtain ⟨h1, h2⟩ := xQ_spec' hf hφ j2 ⟨(not_le.mp h).le, hy.2⟩
    exact Or.inr ⟨_, h1, rfl, h2⟩

theorem ED2_le_H (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ) (HG : Ch13.P1335.HeightGraph θ φ ψ f)
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) : 0 ≤ ED2 θ f ψ ∧ ED2 θ f ψ ≤ Q2 θ f (θ / 2) :=
  ⟨(ED2_mem_le hψ HG ⟨hψ, le_rfl⟩).1, by rw [j2]; exact (Q2_mem_le hφ HG j2 ⟨hφ, le_rfl⟩).2⟩

theorem memL_ED (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (HG : Ch13.P1335.HeightGraph θ φ ψ f) (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) {x : ℝ}
    (hx : x ∈ Icc 0 ψ) :
    ED2 θ f x ∈ Icc 0 (Q2 θ f (θ / 2)) ∧ ED1 θ f x = σL θ f φ ψ (ED2 θ f x) := by
  have hE := ED2_le_H hψ hφ HG j2
  have hm := ED2_mem_le hψ HG hx
  exact ⟨⟨hm.1, hm.2.trans hE.2⟩, (σL_ED' hf hψ HG hx).symm⟩

theorem memL_Q (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (HG : Ch13.P1335.HeightGraph θ φ ψ f) (j1 : ED1 θ f ψ = Q1 θ f (θ - φ))
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    Q2 θ f x ∈ Icc 0 (Q2 θ f (θ / 2)) ∧ Q1 θ f x = σL θ f φ ψ (Q2 θ f x) := by
  have hE := ED2_le_H hψ hφ HG j2
  have hm := Q2_mem_le hφ HG j2 hx
  exact ⟨⟨hE.1.trans hm.1, hm.2⟩, (σL_Q' hf hψ hφ HG j1 j2 hx).symm⟩

/-- The points of the left half of `Σ` are the points `(σ_L(y), y)`, `0 ≤ y ≤ H`. -/
theorem mem_setL (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (HG : Ch13.P1335.HeightGraph θ φ ψ f) (j1 : ED1 θ f ψ = Q1 θ f (θ - φ))
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) {l : ℝ²} (hl : l ∈ setL θ f φ ψ) :
    l 1 ∈ Icc 0 (Q2 θ f (θ / 2)) ∧ l 0 = σL θ f φ ψ (l 1) := by
  rcases hl with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rw [mk_zero, mk_one]
  · exact memL_ED hf hψ hφ HG j2 hx
  · exact memL_Q hf hψ hφ HG j1 j2 hx

/-- The points of the right half of `Σ` are the points `(M − σ_L(y), y)`, `0 ≤ y ≤ H`. -/
theorem mem_setR (hs : sin θ ≠ 0) (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (HG : Ch13.P1335.HeightGraph θ φ ψ f) (j1 : ED1 θ f ψ = Q1 θ f (θ - φ))
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) {r : ℝ²} (hr : r ∈ setR θ f φ ψ) :
    r 1 ∈ Icc 0 (Q2 θ f (θ / 2)) ∧ r 0 = Mid θ f - σL θ f φ ψ (r 1) := by
  rcases hr with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rw [mk_zero, mk_one]
  · have hx' : θ - x ∈ Icc 0 ψ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := memL_ED hf hψ hφ HG j2 hx'
    have e1 := FiveSofa.ED1_eq (θ := θ) hf (θ - x)
    have e2 := FiveSofa.ED2_eq (θ := θ) hf (θ - x)
    rw [sub_sub_cancel] at e1 e2
    rw [← e2]
    exact ⟨h.1, by linarith [h.2]⟩
  · have hx' : θ - x ∈ Icc (θ / 2) (θ - φ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := memL_Q hf hψ hφ HG j1 j2 hx'
    have e1 := FiveSofa.Q1_sub hs hf x
    have e2 := FiveSofa.Q2_sub hs hf x
    rw [← e2]
    exact ⟨h.1, by linarith [h.2]⟩

theorem σL_H (hs : sin θ ≠ 0) (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (HG : Ch13.P1335.HeightGraph θ φ ψ f) (j1 : ED1 θ f ψ = Q1 θ f (θ - φ))
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) :
    σL θ f φ ψ (Q2 θ f (θ / 2)) = Mid θ f / 2 := by
  rw [σL_Q' hf hψ hφ HG j1 j2 ⟨le_rfl, hφ⟩]
  have := FiveSofa.Q1_sub hs hf (θ / 2)
  rw [show θ - θ / 2 = θ / 2 by ring] at this
  linarith

/-- **The region between the two halves of `Σ`, above the floor, is the open niche `N`**
(height by height, `P1335.nicheO`). -/
theorem region_eq (hs : sin θ ≠ 0) (hf : Continuous f) (hψ : 0 ≤ ψ) (hφ : θ / 2 ≤ θ - φ)
    (HG : Ch13.P1335.HeightGraph θ φ ψ f) (j1 : ED1 θ f ψ = Q1 θ f (θ - φ))
    (j2 : ED2 θ f ψ = Q2 θ f (θ - φ)) :
    {p : ℝ² | 0 < p 1 ∧ ∃ l ∈ setL θ f φ ψ, ∃ r ∈ setR θ f φ ψ,
      l 1 = p 1 ∧ r 1 = p 1 ∧ l 0 < p 0 ∧ p 0 < r 0} = Ch13.P1335.nicheO θ φ ψ f := by
  ext p
  constructor
  · rintro ⟨hp, l, hl, r, hr, hl1, hr1, hlx, hxr⟩
    obtain ⟨hlH, hl0⟩ := mem_setL hf hψ hφ HG j1 j2 hl
    obtain ⟨-, hr0⟩ := mem_setR hs hf hψ hφ HG j1 j2 hr
    rw [hl1] at hlH hl0
    rw [hr1] at hr0
    refine ⟨hp, lt_of_le_of_ne hlH.2 fun e => ?_, hl0 ▸ hlx, hr0 ▸ hxr⟩
    rw [e, σL_H hs hf hψ hφ HG j1 j2] at hl0 hr0
    linarith
  · rintro ⟨hp, hpH, hl, hr⟩
    have hy : p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨hp.le, hpH.le⟩
    refine ⟨hp, !₂[σL θ f φ ψ (p 1), p 1], ?_, !₂[Mid θ f - σL θ f φ ψ (p 1), p 1], ?_,
      by simp, by simp, by simpa using hl, by simpa using hr⟩
    · rcases σL_cases hf hψ hφ j2 hy with ⟨x, hx, e1, e2⟩ | ⟨x, hx, e1, e2⟩
      · exact Or.inl ⟨x, hx, by beta_reduce; rw [e1, e2]⟩
      · exact Or.inr ⟨x, hx, by beta_reduce; rw [e1, e2]⟩
    · rcases σL_cases hf hψ hφ j2 hy with ⟨x, hx, e1, e2⟩ | ⟨x, hx, e1, e2⟩
      · refine Or.inl ⟨θ - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
        have f1 := FiveSofa.ED1_eq (θ := θ) hf x
        have f2 := FiveSofa.ED2_eq (θ := θ) hf x
        beta_reduce
        rw [← f2, e2, show EB1 θ f (θ - x) = Mid θ f - ED1 θ f x by linarith, e1]
      · refine Or.inr ⟨θ - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
        have f1 := FiveSofa.Q1_sub hs hf x
        have f2 := FiveSofa.Q2_sub hs hf x
        beta_reduce
        rw [f2, e2, f1, e1]

end Graph

/-! ## The swept niche of `G_θ` -/

/-- The facts behind (G4) for an arm `f` of `G_θ` with datum `(φ, ψ)`: the tail hypotheses,
`G_θ = sofaOfArm θ f`, the left half of `Σ` is a graph over the height (`HeightGraph`), the wedges
above the floor sweep out exactly the open niche `N` (height by height, `P1335.nicheO`), and `N`
lies in the cap. -/
structure SweptG (θ φ ψ : ℝ) (f : ℝ → ℝ) : Prop where
  tail : ∃ ρ E, TailD θ φ ψ f ρ E
  hG : Gobtuse θ = sofaOfArm θ f
  hφ : θ / 2 ≤ θ - φ
  HG : Ch13.P1335.HeightGraph θ φ ψ f
  swept : ∀ p : ℝ², 0 < p 1 →
    ((∃ t ∈ Icc 0 θ, InWedge θ f t (p 0) (p 1)) ↔ p ∈ Ch13.P1335.nicheO θ φ ψ f)
  inCap : ∀ p ∈ Ch13.P1335.nicheO θ φ ψ f, InCap θ f (p 0) (p 1)

/-- The five-phase family, `π/2 < θ < θ₂`: the swept niche is Lemma 8.5.5 in the form
`ObtuseMono.SliceHyp.wedgeSlice_eq_Ioo` (the union of the wedges at height `y < H` is the open
interval between the two halves of `Σ`) and `wedgeSlice_empty` (no wedge reaches `H`). -/
theorem sweptG_five {θ : ℝ} (h0 : π / 2 < θ) (h2 : θ < θ₂) :
    SweptG θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
      (ObtuseMono.armO θ) := by
  have H := tailD_five Ch21.po Ch21.valid h0 h2 (Ch21.sigma θ h0 h2)
  obtain ⟨a, b, D⟩ := Ch21.sigma θ h0 h2
  have S := ObtuseMono.sliceHyp_branch Ch21.po Ch21.valid ⟨h0, h2⟩ D
  refine ⟨⟨_, _, H⟩, ObtuseMono.Gobtuse_eq_armO h2, by linarith [S.D.hφm],
    ⟨S.D.ED2_mono, S.D.Q2_anti.mono fun x hx => ⟨hx.1, by linarith [hx.2, S.D.hφ]⟩⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · show p 0 ∈ FiveSofa.wedgeSlice θ (ObtuseMono.armO θ) (p 1) ↔ _
    rcases lt_or_ge (p 1) (Q2 θ (ObtuseMono.armO θ) (θ / 2)) with hlt | hge
    · rw [S.wedgeSlice_eq_Ioo ⟨hp.le, hlt⟩]
      exact ⟨fun h => ⟨hp, hlt, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
    · rw [S.wedgeSlice_empty hge]
      exact ⟨fun h => (Set.notMem_empty _ h).elim, fun h => absurd h.2.1 (not_lt.2 hge)⟩
  · obtain ⟨hy0, hyH, hl, hr⟩ := hp
    have hy1 : p 1 < 1 := hyH.trans_le S.H_le_one
    rw [S.inCap_iff ⟨hy0, hy1⟩]
    have := S.capL_le_a ⟨hy0, hy1⟩
    have := S.a_le_σL ⟨hy0.le, hyH.le⟩
    constructor <;> linarith

/-- The three-phase family, `θ₂ ≤ θ ≤ θ_c`: the swept niche is `ThreeSofa.SweptNiche`
(Section 16.5.1, `ThreeSofa.sweptNiche_on'`), whose left boundary `Ln` is `σ_L`. -/
theorem sweptG_three {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    SweptG θ (threePhaseAngle θ) (θ - threePhaseAngle θ)
      (threePhaseArm θ (threePhaseAngle θ)) := by
  obtain ⟨H, h1, h1', hT2, hN, hW, -⟩ := three_hyp h2 hc
  have T := tailD_three h2 hc
  have A := three_armFacts h2 hc
  set t₁ := threePhaseAngle θ with ht₁
  set f := threePhaseArm θ t₁ with hfdef
  have hf : Continuous f := A.cont
  have hψ : 0 ≤ θ - t₁ := H.psi_pos.le
  have hφ : θ / 2 ≤ θ - t₁ := by linarith [H.t1_lt]
  have eD : ∀ τ ∈ Icc 0 (θ - t₁), ED2 θ f τ = ThreeSofa.ey θ t₁ τ := fun τ hτ => by
    simp only [ThreeSofa.ey]; rw [H.cy_eq hτ.1 hτ.2]; rfl
  have eE : ∀ τ ∈ Icc 0 (θ - t₁), ED1 θ f τ = ThreeSofa.ex θ t₁ τ := fun τ hτ => by
    simp only [ThreeSofa.ex]; rw [H.cx_eq hτ.1 hτ.2]; rfl
  have HG : Ch13.P1335.HeightGraph θ t₁ (θ - t₁) f :=
    ⟨fun a ha b hb hab => by
      rw [eD a ha, eD b hb]; exact H.ey_strictMono h1 h1' hT2 ha hb hab,
     H.qy_strictAnti h1⟩
  have Ln_eq : ∀ y ∈ Icc 0 (ThreeSofa.Hn θ t₁), ThreeSofa.Ln θ t₁ y = σL θ f t₁ (θ - t₁) y := by
    intro y hy
    rcases le_or_gt y (ThreeSofa.qy θ t₁ (θ - t₁)) with h | h
    · obtain ⟨τ, hτ, e1, e2⟩ := H.Ln_tail h1 h1' hT2 ⟨hy.1, h⟩
      rw [e2, ← e1, ← eD τ hτ, σL_ED' hf hψ HG hτ, eE τ hτ]
    · obtain ⟨κ, hκ, e1, e2⟩ := H.Ln_core h1 h1' hT2 ⟨h, hy.2⟩
      rw [e2, ← e1]
      exact (σL_Q' hf hψ hφ HG T.join1 T.join2 hκ).symm
  have hM : 2 * ThreeSofa.x0 θ t₁ = Mid θ f := by
    simp only [ThreeSofa.x0, ThreeSofa.mid, FiveSofa.Mid, ThreeSofa.Y0, FiveSofa.Y1]; ring
  refine ⟨⟨_, _, T⟩, Gobtuse_of_le h2, hφ, HG, fun p hp => ?_, fun p hp => ?_⟩
  · by_cases hy1 : p 1 ≤ 1
    · refine (hN (p 0) (p 1) hp.le hy1).trans ⟨?_, ?_⟩
      · rintro ⟨hlt, hl, hr⟩
        have e := Ln_eq (p 1) ⟨hp.le, hlt.le⟩
        exact ⟨hp, hlt, by rw [← e]; exact hl, by rw [← e, ← hM]; exact hr⟩
      · rintro ⟨-, hlt, hl, hr⟩
        have e := Ln_eq (p 1) ⟨hp.le, hlt.le⟩
        exact ⟨hlt, by rw [e]; exact hl, by rw [e, hM]; exact hr⟩
    · refine ⟨fun ⟨t, ht, hw⟩ => ?_, fun hn => ?_⟩
      · have := (FiveSofa.lt_Q2_of_inWedge A.pos A.lt ht hw).trans_le (A.height t ht)
        exact absurd this.le hy1
      · have := hn.2.1.trans_le (A.height (θ / 2) ⟨by linarith [A.pos], by linarith [A.pos]⟩)
        exact absurd this.le hy1
  · obtain ⟨hy0, hyH, hl, hr⟩ := hp
    have hHn : Q2 θ f (θ / 2) ≤ 1 := H.Hn_le_one h1 h1' hT2
    have hy1 : p 1 ≤ 1 := hyH.le.trans hHn
    refine ⟨hy0.le, hy1, (H.cap_iff ⟨hy0.le, hy1⟩ h1 h1' hT2).2 ?_⟩
    have e := Ln_eq (p 1) ⟨hy0.le, hyH.le⟩
    have a1 := H.Lc_le_cx0 h1 h1' hT2 hW ⟨hy0.le, hy1⟩
    have a2 := H.cx0_le_Ln h1 h1' hT2 hW ⟨hy0.le, hyH.le⟩
    rw [e] at a2
    constructor <;> linarith

theorem sweptG_exists {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    ∃ f, SweptG θ (phiG θ) (psiG θ) f := by
  rcases lt_or_ge θ θ₂ with h | h
  · rw [phiG_of_lt h, psiG_of_lt h]; exact ⟨_, sweptG_five h0 h⟩
  · rw [phiG_of_le h, psiG_of_le h]; exact ⟨_, sweptG_three h hc⟩

namespace SweptG

variable {θ φ ψ : ℝ} {f : ℝ → ℝ} (W : SweptG θ φ ψ f)
include W

local notation "𝒦" => capOf θ (sofaOfArm θ f)

/-- `N(K) ∩ {p₂ > 0} = N` (the open niche, height by height). -/
theorem niche_eq : nicheI θ 𝒦 ∩ {p | 0 < p 1} = Ch13.P1335.nicheO θ φ ψ f := by
  obtain ⟨ρ, E, T⟩ := W.tail
  rw [T.A.nicheI_capOf_eq, T.A.nicheI_eq]
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => (W.swept p h.2).1 h.1, fun h => ⟨(W.swept p h.1).2 h, h.1⟩⟩

theorem nicheO_subset : Ch13.P1335.nicheO θ φ ψ f ⊆ 𝒦 := by
  obtain ⟨ρ, E, T⟩ := W.tail
  exact fun p hp => (T.A.mem_K_iff p).2 (W.inCap p hp)

theorem arcL_eq : arcL θ 𝒦 φ ψ = setL θ f φ ψ := by
  obtain ⟨ρ, E, T⟩ := W.tail
  have := T.hφ0
  have := T.hψχ
  have := T.hθ
  unfold arcL setL
  congr 1
  · exact image_congr fun x hx => Ch19P1932.TailD.tailPtD_eq T ⟨hx.1, by linarith [hx.2]⟩
  · exact image_congr fun x hx => T.A.innerC_K ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem arcR_eq : arcR θ 𝒦 φ ψ = setR θ f φ ψ := by
  obtain ⟨ρ, E, T⟩ := W.tail
  have := T.hφ0
  have := T.hψχ
  have := T.hθ
  unfold arcR setR
  congr 1
  · exact image_congr fun x hx => Ch19P1932.TailD.tailPtB_eq T ⟨by linarith [hx.1], hx.2⟩
  · exact image_congr fun x hx => T.A.innerC_K ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem region_eq' : nicheRegion θ 𝒦 φ ψ = Ch13.P1335.nicheO θ φ ψ f := by
  obtain ⟨ρ, E, T⟩ := W.tail
  unfold nicheRegion
  rw [W.arcL_eq, W.arcR_eq]
  exact region_eq T.hs.ne' T.hf T.hψ0.le W.hφ W.HG T.join1 T.join2

end SweptG

/-! ## Proposition 19.3.2 (G4) -/

/-- **Proposition 19.3.2 (G4)**, the region part. Let `π/2 < θ ≤ θ_c` and `K* = K_{G_θ}` with
datum `(φ_G, ψ_G)`. Then

* `N(K*) ∩ {p₂ > 0} ⊆ K*`;
* `N(K*) ∩ {p₂ > 0}` is the open region bounded by `E_D|_{[0, ψ_G]}`, `q|_{I_G}`,
  `E_B|_{[θ − ψ_G, θ]}` and the floor (`nicheRegion`): the points above the floor that lie, at
  their own height, strictly between a point of the left arc `E_D([0, ψ_G]) ∪ q([θ/2, θ − φ_G])`
  and a point of the right arc `q([φ_G, θ/2]) ∪ E_B([θ − ψ_G, θ])` (`E_D`, `E_B`, `q` are the
  tail points and inner corners of `K*`: `tailPtD`, `tailPtB`, `innerC`);
* for the arm `f` of `G_θ`, the left arc is a graph over the height (`HeightGraph`), and the
  region is the height-by-height open niche `P1335.nicheO` of Definition 13.3.4, the set whose
  closure-and-boundary analysis is `Ch13_P1335J.lean`. -/
theorem proposition_19_3_2_G4 {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    nicheI θ (Kstar θ) ∩ {p | 0 < p 1} ⊆ Kstar θ ∧
    nicheI θ (Kstar θ) ∩ {p | 0 < p 1} = nicheRegion θ (Kstar θ) (phiG θ) (psiG θ) ∧
    ∃ f : ℝ → ℝ, Gobtuse θ = sofaOfArm θ f ∧
      Ch13.P1335.HeightGraph θ (phiG θ) (psiG θ) f ∧
      nicheI θ (Kstar θ) ∩ {p | 0 < p 1} = Ch13.P1335.nicheO θ (phiG θ) (psiG θ) f ∧
      arcL θ (Kstar θ) (phiG θ) (psiG θ) = setL θ f (phiG θ) (psiG θ) ∧
      arcR θ (Kstar θ) (phiG θ) (psiG θ) = setR θ f (phiG θ) (psiG θ) := by
  obtain ⟨f, W⟩ := sweptG_exists h0 hc
  have hK : Kstar θ = capOf θ (sofaOfArm θ f) := by rw [Kstar, W.hG]
  rw [hK, W.niche_eq]
  exact ⟨W.nicheO_subset, W.region_eq'.symm, f, W.hG, W.HG, rfl, W.arcL_eq, W.arcR_eq⟩

end AngledSofa.Obtuse.PatternI.Ch19P1932G4
