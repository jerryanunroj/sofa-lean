import SofaProof.Paper.Ch13_L1333
import SofaProof.Paper.Ch13_L1336
import SofaProof.Paper.Ch13_T1345Sofa
import SofaProof.ObtuseMono.SliceArea

/-!
# Proposition 13.3.5 (Assembly) for a balanced datum: the sofa and its hallway containment

Let `(f; φ, ψ)` be a balanced datum (Definition 13.3.1, `Ch13.BalancedDatum`) with `ρ_β ≥ 0`
and `ℓ > 0`, and let `Σ = E_D([0, ψ]) ∪ q([φ, θ - φ]) ∪ E_B([θ - ψ, θ])` (`sigma`).  The
conditions of Definition 13.3.4 are stated literally:

* (N1) (`N1`): `Σ` is a simple arc (`SimpleSigma`: the three pieces are injective, consecutive
  pieces meet only at the junctions `E_D(ψ) = q(θ - φ)` and `E_B(θ - ψ) = q(φ)`, the two tails
  are disjoint), and `Σ \ {E_D(0), E_B(θ)} ⊂ (x₀ - ℓ, x₀ + ℓ) × (0, 1)`;
* (N2) (`N2`): `Σ ∩ W(t) = ∅` for all `0 < t < θ`.

**The niche.**  The paper takes `N` to be the interior of the Jordan curve `Σ ∪ b`.  Mathlib has
no Jordan curve theorem, so, as for the three-phase datum (`ThreeSofa.Valid3.sofa`), `N ∪ b°` is
described height by height: at a height `0 ≤ y < H = q₂(θ/2)` it is the open interval between the
point `(σ_L(y), y)` of the left half `E_D([0, ψ]) ∪ q([θ/2, θ - φ])` of `Σ` and its mirror image
`(M - σ_L(y), y)` (`niche`, with `σ_L = FiveSofa.SigmaData.σL`, `M = 2 x₀`).  This needs the left
half of `Σ` to be a graph over the height, which is the hypothesis `HeightGraph`: `E_D₂` is
strictly increasing on `[0, ψ]` and `q₂` strictly decreasing on `[θ/2, θ - φ]`.  This hypothesis
is **not** part of the printed Proposition 13.3.5; it holds for both families of the paper (for
the five-phase datum by Lemma 13.3.6 and the proof of Theorem 13.5.4, see `Ch13_T1354Sofa`).
That the left half of `Σ` lies to the left of the axis (except at the apex) is *derived* from
(N1) and the symmetry of `Σ`.

`S = K \ (N ∪ b°)` is `sofa`.  This file proves the topological half of Proposition 13.3.5:

* every open wedge `W(t)`, `t ∈ [0, θ]`, meets the closed upper half-plane only inside
  `N ∪ b°` (`Hyp.wedge_niche`), by the argument "Which side of the arc?" of the proof: an open
  set `Uo` whose trace on the upper half-plane is `N ∪ b°`, a closure argument through (N2)
  (`Hyp.mem_Uo_of_closure`), the phase-I wedges located by their floor intercept
  `E_D(0)₁ + tan(t/2)/2` (`Hyp.base_I`), the core wedges linked through a continuous family of
  interior points (`Hyp.coreMid_Uo`), and reflection for the last phase;
* `S ⊆ G_θ = sofaOfArm θ f`, so `S ⊂ L_t(y(t))` for every `t ∈ [0, θ]` (`Hyp.sofa_subset`);
* `S` is compact (`Hyp.isCompact_sofa`) and connected (`Hyp.isConnected_sofa`).

The area (13.4) is in `Ch13_P1335Area.lean`, and the assembled statement
(`proposition_13_3_5`) in `Ch13_P1335Main.lean`.
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono

set_option linter.unusedSectionVars false

/-- The niche boundary `Σ = E_D([0, ψ]) ∪ q([φ, θ - φ]) ∪ E_B([θ - ψ, θ])` (D-tail, core, B-tail),
introduced after Definition 13.3.1. -/
def sigma (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x => pt (ED1 θ f x) (ED2 θ f x)) '' Icc 0 ψ ∪
    (fun x => pt (Q1 θ f x) (Q2 θ f x)) '' Icc φ (θ - φ) ∪
    (fun x => pt (EB1 θ f x) (EB2 θ f x)) '' Icc (θ - ψ) θ

/-- The half-width `ℓ = ∫_0^θ ρ_β cos t dt` (Lemma 13.3.2). -/
def ell (θ : ℝ) (f f' : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t

/-- **`Σ` is a simple arc**: traversing the D-tail, the reversed core and the B-tail, each piece
is injective, consecutive pieces meet only at their common end (`E_D(ψ) = q(θ - φ)`,
`E_B(θ - ψ) = q(φ)`), and the two tails are disjoint.  (The same as `T1354.SimpleArc`.) -/
def SimpleSigma (θ φ ψ : ℝ) (f : ℝ → ℝ) : Prop :=
  InjOn (fun x => (ED1 θ f x, ED2 θ f x)) (Icc 0 ψ) ∧
  InjOn (fun x => (Q1 θ f x, Q2 θ f x)) (Icc φ (θ - φ)) ∧
  InjOn (fun x => (EB1 θ f x, EB2 θ f x)) (Icc (θ - ψ) θ) ∧
  (ED1 θ f ψ, ED2 θ f ψ) = (Q1 θ f (θ - φ), Q2 θ f (θ - φ)) ∧
  (EB1 θ f (θ - ψ), EB2 θ f (θ - ψ)) = (Q1 θ f φ, Q2 θ f φ) ∧
  (∀ x ∈ Icc 0 ψ, ∀ t ∈ Icc φ (θ - φ),
    (ED1 θ f x, ED2 θ f x) = (Q1 θ f t, Q2 θ f t) → x = ψ ∧ t = θ - φ) ∧
  (∀ x ∈ Icc (θ - ψ) θ, ∀ t ∈ Icc φ (θ - φ),
    (EB1 θ f x, EB2 θ f x) = (Q1 θ f t, Q2 θ f t) → x = θ - ψ ∧ t = φ) ∧
  (∀ x ∈ Icc 0 ψ, ∀ y ∈ Icc (θ - ψ) θ, (ED1 θ f x, ED2 θ f x) ≠ (EB1 θ f y, EB2 θ f y))

/-- **(N1)** of Definition 13.3.4: `Σ` is a simple arc, and
`Σ \ {E_D(0), E_B(θ)} ⊂ (x₀ - ℓ, x₀ + ℓ) × (0, 1)`, with `x₀ = q₁(θ/2)`. -/
def N1 (θ φ ψ : ℝ) (f f' : ℝ → ℝ) : Prop :=
  SimpleSigma θ φ ψ f ∧
    ∀ p ∈ sigma θ φ ψ f, p ≠ pt (ED1 θ f 0) (ED2 θ f 0) → p ≠ pt (EB1 θ f θ) (EB2 θ f θ) →
      p 0 ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧ p 1 ∈ Ioo 0 1

/-- **(N2)** of Definition 13.3.4: `Σ ∩ W(t) = ∅` for all `0 < t < θ`. -/
def N2 (θ φ ψ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 θ, ∀ p ∈ sigma θ φ ψ f, ¬ InWedge θ f t (p 0) (p 1)

/-- The left half `E_D([0, ψ]) ∪ q([θ/2, θ - φ])` of `Σ` is a graph over the height: `E_D₂` is
strictly increasing on `[0, ψ]` and `q₂` strictly decreasing on `[θ/2, θ - φ]`.  (Not a hypothesis
of the printed Proposition 13.3.5; see the module docstring.) -/
def HeightGraph (θ φ ψ : ℝ) (f : ℝ → ℝ) : Prop :=
  StrictMonoOn (ED2 θ f) (Icc 0 ψ) ∧ StrictAntiOn (Q2 θ f) (Icc (θ / 2) (θ - φ))

/-- **`N ∪ b°`**, the open niche together with the open base, height by height: at a height
`0 ≤ y < H = q₂(θ/2)` the open interval between `(σ_L(y), y) ∈ Σ` and `(M - σ_L(y), y) ∈ Σ`;
at `y = 0` this interval is the open base `b° = (E_D(0), E_B(θ))`. -/
def niche (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Obtuse.PatternI.nicheOf (SigmaData.σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f)

/-- **The set `S = K \ (N ∪ b°)` of Definition 13.3.4**, with `K = cap θ f` the cap of
Lemma 13.3.3. -/
def sofa (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  cap θ f \ niche θ φ ψ f

/-- **The hypotheses of Proposition 13.3.5**: a balanced datum with `ρ_β ≥ 0`, `ℓ > 0`, (N1) and
(N2), together with `HeightGraph` (see the module docstring). -/
structure Hyp (θ : ℝ) (f f' : ℝ → ℝ) (φ ψ : ℝ) (Sb : Set ℝ) : Prop where
  D : BalancedDatum θ f f' φ ψ Sb
  hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t
  hℓ : 0 < ell θ f f'
  n1 : N1 θ φ ψ f f'
  n2 : N2 θ φ ψ f
  hg : HeightGraph θ φ ψ f

theorem pt_inj {a b c d : ℝ} (h : pt a b = pt c d) : a = c ∧ b = d :=
  ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩

/-- An extension of `σ_L` by constants outside `[0, H]`. -/
def Lne (θ φ ψ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  SigmaData.σL θ f φ ψ (max 0 (min y (Q2 θ f (θ / 2))))

/-- An open set of the plane whose trace on the closed upper half-plane is `N ∪ b°`. -/
def Uo (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 < Q2 θ f (θ / 2) ∧ Lne θ φ ψ f (p 1) < p 0 ∧ p 0 < Mid θ f - Lne θ φ ψ f (p 1)}

/-- The point of `W(κ)` at half the apex height, midway between the two walls. -/
def coreMid (θ : ℝ) (f : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (Lw θ f κ (Q2 θ f κ / 2) + Rw θ f κ (Q2 θ f κ / 2)) / 2

namespace Hyp

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : Hyp θ f f' φ ψ Sb)
include H

/-! ### Basic facts -/

theorem h0 : 0 < θ := H.D.hθ
theorem hπ : θ < π := H.D.hθπ
theorem hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi H.h0 H.hπ
theorem hf : Continuous f := H.D.hf
theorem hφ : 0 < φ := H.D.hφ
theorem hφm : φ < θ / 2 := H.D.hφθ
theorem hφψ : φ < ψ := H.D.hφψ
theorem hψχ : ψ ≤ θ - φ := H.D.hψ
theorem hψ : 0 < ψ := H.hφ.trans H.hφψ
theorem hψθ : ψ < θ := by linarith [H.hψχ, H.hφ]
theorem m_lt_χ : θ / 2 < θ - φ := by linarith [H.hφm]
theorem hℓ0 : 0 ≤ ell θ f f' := H.hℓ.le

theorem Mid_eq : Mid θ f = 2 * Q1 θ f (θ / 2) := H.D.Mid_eq

theorem ED_zero : ED1 θ f 0 = Q1 θ f (θ / 2) - ell θ f f' ∧ ED2 θ f 0 = 0 := by
  obtain ⟨-, -, -, -, -, h, -⟩ := H.D.lemma_13_3_2
  exact h

theorem EB_self : EB1 θ f θ = Q1 θ f (θ / 2) + ell θ f f' ∧ EB2 θ f θ = 0 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := H.D.lemma_13_3_2
  exact h

theorem EB1_eq (x : ℝ) : EB1 θ f x = Mid θ f - ED1 θ f (θ - x) := by
  rw [ED1_eq H.hf, sub_sub_cancel, sub_sub_cancel]

theorem EB2_eq (x : ℝ) : EB2 θ f x = ED2 θ f (θ - x) := by
  rw [ED2_eq H.hf, sub_sub_cancel]

theorem Q1_refl (x : ℝ) : Q1 θ f (θ - x) = Mid θ f - Q1 θ f x := Q1_sub H.hs.ne' H.hf x
theorem Q2_refl (x : ℝ) : Q2 θ f (θ - x) = Q2 θ f x := Q2_sub H.hs.ne' H.hf x

theorem ED_mem {x : ℝ} (hx : x ∈ Icc 0 ψ) : pt (ED1 θ f x) (ED2 θ f x) ∈ sigma θ φ ψ f :=
  Or.inl (Or.inl ⟨x, hx, rfl⟩)
theorem Q_mem {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : pt (Q1 θ f x) (Q2 θ f x) ∈ sigma θ φ ψ f :=
  Or.inl (Or.inr ⟨x, hx, rfl⟩)
theorem EB_mem {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) : pt (EB1 θ f x) (EB2 θ f x) ∈ sigma θ φ ψ f :=
  Or.inr ⟨x, hx, rfl⟩

/-- The mirror image of a point of `Σ` is in `Σ`. -/
theorem sigma_reflect {x y : ℝ} (h : pt x y ∈ sigma θ φ ψ f) : pt (Mid θ f - x) y ∈ sigma θ φ ψ f := by
  rcases h with (⟨t, ht, e⟩ | ⟨t, ht, e⟩) | ⟨t, ht, e⟩
  · obtain ⟨e1, e2⟩ := pt_inj e
    have := H.EB_mem (x := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [H.EB1_eq, H.EB2_eq, sub_sub_cancel, e1, e2] at this
  · obtain ⟨e1, e2⟩ := pt_inj e
    have := H.Q_mem (x := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [H.Q1_refl, H.Q2_refl, e1, e2] at this
  · obtain ⟨e1, e2⟩ := pt_inj e
    have := H.ED_mem (x := θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : ED1 θ f (θ - t) = Mid θ f - EB1 θ f t := by rw [H.EB1_eq]; ring
    have h2 : ED2 θ f (θ - t) = EB2 θ f t := by rw [H.EB2_eq]
    rwa [h1, h2, e1, e2] at this

/-! ### Consequences of (N1) -/

theorem ED_ne_zero {x : ℝ} (hx : x ∈ Ioc 0 ψ) :
    pt (ED1 θ f x) (ED2 θ f x) ≠ pt (ED1 θ f 0) (ED2 θ f 0) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  have := H.n1.1.1 (Ioc_subset_Icc_self hx) ⟨le_rfl, H.hψ.le⟩ (Prod.ext e1 e2)
  exact hx.1.ne' this

theorem ED_ne_EB {x y : ℝ} (hx : x ∈ Icc 0 ψ) (hy : y ∈ Icc (θ - ψ) θ) :
    pt (ED1 θ f x) (ED2 θ f x) ≠ pt (EB1 θ f y) (EB2 θ f y) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  exact H.n1.1.2.2.2.2.2.2.2 x hx y hy (Prod.ext e1 e2)

theorem Q_ne_ED0 {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    pt (Q1 θ f x) (Q2 θ f x) ≠ pt (ED1 θ f 0) (ED2 θ f 0) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  have := (H.n1.1.2.2.2.2.2.1 0 ⟨le_rfl, H.hψ.le⟩ x hx (Prod.ext e1.symm e2.symm)).1
  exact H.hψ.ne this

theorem Q_ne_EBθ {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    pt (Q1 θ f x) (Q2 θ f x) ≠ pt (EB1 θ f θ) (EB2 θ f θ) := fun e => by
  obtain ⟨e1, e2⟩ := pt_inj e
  have := (H.n1.1.2.2.2.2.2.2.1 θ ⟨by linarith [H.hψ], le_rfl⟩ x hx
    (Prod.ext e1.symm e2.symm)).1
  linarith [H.hψ]

/-- The D-tail after its first point lies in the open rectangle. -/
theorem rectED {x : ℝ} (hx : x ∈ Ioc 0 ψ) :
    ED1 θ f x ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧
      ED2 θ f x ∈ Ioo 0 1 := by
  have := H.n1.2 _ (H.ED_mem (Ioc_subset_Icc_self hx)) (H.ED_ne_zero hx)
    (H.ED_ne_EB (Ioc_subset_Icc_self hx) ⟨by linarith [H.hψ], le_rfl⟩)
  simpa using this

/-- The core lies in the open rectangle. -/
theorem rectQ {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) :
    Q1 θ f x ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧
      Q2 θ f x ∈ Ioo 0 1 := by
  have := H.n1.2 _ (H.Q_mem hx) (H.Q_ne_ED0 hx) (H.Q_ne_EBθ hx)
  simpa using this

/-- **The D-tail lies strictly left of the axis** (from (N1): a crossing of the axis would be a
common point of the two tails). -/
theorem ED1_lt_x0 {x : ℝ} (hx : x ∈ Icc 0 ψ) : ED1 θ f x < Q1 θ f (θ / 2) := by
  by_contra hle
  push Not at hle
  have h0 : ED1 θ f 0 < Q1 θ f (θ / 2) := by rw [H.ED_zero.1]; linarith [H.hℓ]
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hx.1 (continuous_ED1 (θ := θ) H.hf).continuousOn
    ⟨h0.le, hle⟩
  have hcψ : c ∈ Icc 0 ψ := ⟨hc.1, hc.2.trans hx.2⟩
  refine H.ED_ne_EB hcψ (y := θ - c) ⟨by linarith [hcψ.2], by linarith [hc.1]⟩ ?_
  rw [H.EB1_eq, H.EB2_eq, sub_sub_cancel, hcv, H.Mid_eq]
  congr 1; ring

/-- **The left half of the core lies strictly left of the axis**, except at the apex (from
(N1): a crossing of the axis would be a double point of the core). -/
theorem Q1_lt_x0 {x : ℝ} (hx : x ∈ Ioc (θ / 2) (θ - φ)) : Q1 θ f x < Q1 θ f (θ / 2) := by
  by_contra hle
  push Not at hle
  have hχ : Q1 θ f (θ - φ) < Q1 θ f (θ / 2) := by
    rw [← H.D.junction1]; exact H.ED1_lt_x0 ⟨H.hψ.le, le_rfl⟩
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc' hx.2 (continuous_Q1 (θ := θ) H.hf).continuousOn
    ⟨hχ.le, hle⟩
  have hcm : θ / 2 < c := hx.1.trans_le hc.1
  have hcI : c ∈ Icc φ (θ - φ) := ⟨by linarith [H.hφm], hc.2⟩
  have hcI' : θ - c ∈ Icc φ (θ - φ) := ⟨by linarith [hc.2], by linarith [H.hφm]⟩
  have := H.n1.1.2.1 hcI hcI' (by
    simp only [H.Q1_refl, H.Q2_refl, hcv, H.Mid_eq, Prod.mk.injEq, and_true]; ring)
  linarith

/-! ### Heights -/

theorem ED2_zero : ED2 θ f 0 = 0 := H.ED_zero.2

theorem E_pos : 0 < ED2 θ f ψ := by
  have := H.hg.1 ⟨le_rfl, H.hψ.le⟩ ⟨H.hψ.le, le_rfl⟩ H.hψ
  rwa [H.ED2_zero] at this

theorem E_eq : ED2 θ f ψ = Q2 θ f (θ - φ) := H.D.junction2

theorem E_lt_H : ED2 θ f ψ < Q2 θ f (θ / 2) := by
  rw [H.E_eq]; exact H.hg.2 ⟨le_rfl, H.m_lt_χ.le⟩ ⟨H.m_lt_χ.le, le_rfl⟩ H.m_lt_χ

theorem H_pos : 0 < Q2 θ f (θ / 2) := H.E_pos.trans H.E_lt_H

theorem H_lt_one : Q2 θ f (θ / 2) < 1 := (H.rectQ ⟨H.hφm.le, H.m_lt_χ.le⟩).2.2

theorem image_ED2 : ED2 θ f '' Icc 0 ψ = Icc 0 (ED2 θ f ψ) := by
  rw [(continuous_ED2 (θ := θ) H.hf).continuousOn.image_Icc_of_monotoneOn H.hψ.le
    H.hg.1.monotoneOn, H.ED2_zero]

theorem image_Q2 : Q2 θ f '' Icc (θ / 2) (θ - φ) = Icc (ED2 θ f ψ) (Q2 θ f (θ / 2)) := by
  rw [(continuous_Q2 (θ := θ) H.hf).continuousOn.image_Icc_of_antitoneOn H.m_lt_χ.le
    H.hg.2.antitoneOn, H.E_eq]

theorem xD_spec {y : ℝ} (hy : y ∈ Icc 0 (ED2 θ f ψ)) :
    SigmaData.xD θ f ψ y ∈ Icc 0 ψ ∧ ED2 θ f (SigmaData.xD θ f ψ y) = y := by
  rw [← H.image_ED2] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

theorem xQ_spec {y : ℝ} (hy : y ∈ Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) :
    SigmaData.xQ θ f φ y ∈ Icc (θ / 2) (θ - φ) ∧ Q2 θ f (SigmaData.xQ θ f φ y) = y := by
  rw [← H.image_Q2] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

/-- The point of the left half of `Σ` at a height `0 ≤ y ≤ H`. -/
theorem σL_cases {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    (∃ x ∈ Icc 0 ψ, SigmaData.σL θ f φ ψ y = ED1 θ f x ∧ ED2 θ f x = y) ∨
      (∃ x ∈ Icc (θ / 2) (θ - φ), SigmaData.σL θ f φ ψ y = Q1 θ f x ∧ Q2 θ f x = y) := by
  by_cases h : y ≤ ED2 θ f ψ
  · left
    obtain ⟨h1, h2⟩ := H.xD_spec ⟨hy.1, h⟩
    exact ⟨_, h1, by simp only [SigmaData.σL, if_pos h], h2⟩
  · right
    obtain ⟨h1, h2⟩ := H.xQ_spec ⟨(not_le.1 h).le, hy.2⟩
    exact ⟨_, h1, by simp only [SigmaData.σL, if_neg h], h2⟩

theorem σL_mem_sigma {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    pt (SigmaData.σL θ f φ ψ y) y ∈ sigma θ φ ψ f := by
  rcases H.σL_cases hy with ⟨x, hx, e, e'⟩ | ⟨x, hx, e, e'⟩
  · rw [e, ← e']; exact H.ED_mem hx
  · rw [e, ← e']; exact H.Q_mem ⟨by linarith [hx.1, H.hφm], hx.2⟩

theorem σL_mirror_mem_sigma {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    pt (Mid θ f - SigmaData.σL θ f φ ψ y) y ∈ sigma θ φ ψ f :=
  H.sigma_reflect (H.σL_mem_sigma hy)

theorem σL_ge {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    Q1 θ f (θ / 2) - ell θ f f' ≤ SigmaData.σL θ f φ ψ y := by
  rcases H.σL_cases hy with ⟨x, hx, e, -⟩ | ⟨x, hx, e, -⟩
  · rw [e]
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, H.ED_zero.1]
    · exact (H.rectED ⟨h, hx.2⟩).1.1.le
  · rw [e]; exact (H.rectQ ⟨by linarith [hx.1, H.hφm], hx.2⟩).1.1.le

theorem σL_lt {y : ℝ} (hy : y ∈ Ico 0 (Q2 θ f (θ / 2))) :
    SigmaData.σL θ f φ ψ y < Q1 θ f (θ / 2) := by
  rcases H.σL_cases ⟨hy.1, hy.2.le⟩ with ⟨x, hx, e, -⟩ | ⟨x, hx, e, e'⟩
  · rw [e]; exact H.ED1_lt_x0 hx
  · rw [e]
    refine H.Q1_lt_x0 ⟨lt_of_le_of_ne hx.1 fun h => ?_, hx.2⟩
    rw [← h] at e'
    exact hy.2.ne e'.symm

theorem σL_le {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    SigmaData.σL θ f φ ψ y ≤ Q1 θ f (θ / 2) := by
  rcases eq_or_lt_of_le hy.2 with h | h
  · rcases H.σL_cases hy with ⟨x, hx, e, -⟩ | ⟨x, hx, e, e'⟩
    · rw [e]; exact (H.ED1_lt_x0 hx).le
    · rw [e]
      have : x = θ / 2 := H.hg.2.injOn hx ⟨le_rfl, H.m_lt_χ.le⟩ (e'.trans h)
      rw [this]
  · exact (H.σL_lt ⟨hy.1, h⟩).le

theorem σL_zero : SigmaData.σL θ f φ ψ 0 = Q1 θ f (θ / 2) - ell θ f f' := by
  rcases H.σL_cases ⟨le_rfl, H.H_pos.le⟩ with ⟨x, hx, e, e'⟩ | ⟨x, hx, e, e'⟩
  · have : x = 0 := H.hg.1.injOn hx ⟨le_rfl, H.hψ.le⟩ (e'.trans H.ED2_zero.symm)
    rw [e, this, H.ED_zero.1]
  · have hm : Q2 θ f x ∈ Q2 θ f '' Icc (θ / 2) (θ - φ) := ⟨x, hx, rfl⟩
    rw [H.image_Q2, e'] at hm
    linarith [H.E_pos, hm.1]

theorem continuousOn_σL : ContinuousOn (SigmaData.σL θ f φ ψ) (Icc 0 (Q2 θ f (θ / 2))) := by
  have hE := H.E_pos
  have hEH := H.E_lt_H
  have hD : ContinuousOn (Function.invFunOn (ED2 θ f) (Icc 0 ψ)) (Icc 0 (ED2 θ f ψ)) := by
    have := Acute.continuousOn_invFunOn_image isCompact_Icc
      (continuous_ED2 (θ := θ) H.hf).continuousOn H.hg.1.injOn
    rwa [H.image_ED2] at this
  have hQ : ContinuousOn (Function.invFunOn (Q2 θ f) (Icc (θ / 2) (θ - φ)))
      (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) := by
    have := Acute.continuousOn_invFunOn_image isCompact_Icc
      (continuous_Q2 (θ := θ) H.hf).continuousOn H.hg.2.injOn
    rwa [H.image_Q2] at this
  have hc1 : ContinuousOn (SigmaData.σL θ f φ ψ) (Icc 0 (ED2 θ f ψ)) := by
    refine ((continuous_ED1 (θ := θ) H.hf).comp_continuousOn hD).congr fun y hy => ?_
    simp only [SigmaData.σL, if_pos hy.2, Function.comp, SigmaData.xD]
  have hc2 : ContinuousOn (SigmaData.σL θ f φ ψ) (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) := by
    refine ((continuous_Q1 (θ := θ) H.hf).comp_continuousOn hQ).congr fun y hy => ?_
    simp only [SigmaData.σL, Function.comp, SigmaData.xQ, SigmaData.xD]
    split_ifs with h
    · have hy' : y = ED2 θ f ψ := le_antisymm h hy.1
      subst hy'
      have hmD : ED2 θ f ψ ∈ ED2 θ f '' Icc 0 ψ := ⟨ψ, ⟨H.hψ.le, le_rfl⟩, rfl⟩
      have hmQ : ED2 θ f ψ ∈ Q2 θ f '' Icc (θ / 2) (θ - φ) :=
        ⟨θ - φ, ⟨H.m_lt_χ.le, le_rfl⟩, H.E_eq.symm⟩
      have hD1 := Function.invFunOn_mem hmD
      have hD2 := Function.invFunOn_eq hmD
      have hQ1 := Function.invFunOn_mem hmQ
      have hQ2 := Function.invFunOn_eq hmQ
      have e1 : Function.invFunOn (ED2 θ f) (Icc 0 ψ) (ED2 θ f ψ) = ψ :=
        H.hg.1.injOn hD1 ⟨H.hψ.le, le_rfl⟩ hD2
      have e2 : Function.invFunOn (Q2 θ f) (Icc (θ / 2) (θ - φ)) (ED2 θ f ψ) = θ - φ :=
        H.hg.2.injOn hQ1 ⟨H.m_lt_χ.le, le_rfl⟩ (hQ2.trans H.E_eq)
      rw [e1, e2, H.D.junction1]
    · rfl
  have := hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc H.E_pos.le H.E_lt_H.le] at this

/-! ### The open set `Uo` -/

theorem continuous_Lne : Continuous (Lne θ φ ψ f) := by
  have hp : Continuous fun y => max 0 (min y (Q2 θ f (θ / 2))) := by fun_prop
  exact H.continuousOn_σL.comp_continuous hp fun y =>
    ⟨le_max_left _ _, max_le H.H_pos.le (min_le_right _ _)⟩

omit H in
theorem Lne_eq {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    Lne θ φ ψ f y = SigmaData.σL θ f φ ψ y := by
  simp only [Lne, min_eq_left hy.2, max_eq_right hy.1]

theorem isOpen_Uo : IsOpen (Uo θ φ ψ f) := by
  have hL := H.continuous_Lne
  have c0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
  have c1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
  exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt (hL.comp c1) c0).inter
    (isOpen_lt c0 (continuous_const.sub (hL.comp c1))))

theorem closure_Uo_subset : closure (Uo θ φ ψ f) ⊆
    {p | p 1 ≤ Q2 θ f (θ / 2) ∧ Lne θ φ ψ f (p 1) ≤ p 0 ∧ p 0 ≤ Mid θ f - Lne θ φ ψ f (p 1)} := by
  have hL := H.continuous_Lne
  have c0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
  have c1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
  refine closure_minimal (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) ?_
  exact (isClosed_le c1 continuous_const).inter ((isClosed_le (hL.comp c1) c0).inter
    (isClosed_le c0 (continuous_const.sub (hL.comp c1))))

/-- **A point of an open wedge above the floor that is a limit of points of `Uo` is in `Uo`**:
the boundary of `Uo` in the upper half-plane is `Σ`, which misses every wedge by (N2). -/
theorem mem_Uo_of_closure {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ closure (Uo θ φ ψ f))
    (hy : 0 ≤ p 1) {t : ℝ} (ht : t ∈ Ioo 0 θ) (hw : InWedge θ f t (p 0) (p 1)) :
    p ∈ Uo θ φ ψ f := by
  obtain ⟨hH, hl, hr⟩ := H.closure_Uo_subset hp
  have hyI : p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨hy, hH⟩
  rw [Lne_eq hyI] at hl hr
  have hn := H.n2 t ht _ (H.σL_mem_sigma hyI)
  have hn' := H.n2 t ht _ (H.σL_mirror_mem_sigma hyI)
  simp only [pt_zero, pt_one] at hn hn'
  have hl' : SigmaData.σL θ f φ ψ (p 1) < p 0 := lt_of_le_of_ne hl fun e => hn (e ▸ hw)
  have hr' : p 0 < Mid θ f - SigmaData.σL θ f φ ψ (p 1) :=
    lt_of_le_of_ne hr fun e => hn' (e ▸ hw)
  refine ⟨lt_of_le_of_ne hH fun e => ?_, by rw [Lne_eq hyI]; exact hl',
    by rw [Lne_eq hyI]; exact hr'⟩
  have hle := H.σL_le hyI
  rw [e] at hl' hr'
  have : SigmaData.σL θ f φ ψ (Q2 θ f (θ / 2)) = Q1 θ f (θ / 2) := by
    have := H.σL_le ⟨H.H_pos.le, le_rfl⟩
    rcases H.σL_cases ⟨H.H_pos.le, le_rfl⟩ with ⟨x, hx, e1, e2⟩ | ⟨x, hx, e1, e2⟩
    · exfalso
      have hm : ED2 θ f x ∈ ED2 θ f '' Icc 0 ψ := ⟨x, hx, rfl⟩
      rw [H.image_ED2, e2] at hm
      linarith [H.E_lt_H, hm.2]
    · rw [e1, H.hg.2.injOn hx ⟨le_rfl, H.m_lt_χ.le⟩ e2]
  rw [this] at hl' hr'
  rw [H.Mid_eq] at hr'
  linarith

/-- **A preconnected set of wedge points above the floor that meets `Uo` lies in `Uo`.** -/
theorem subset_Uo {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPreconnected C)
    (hW : ∀ p ∈ C, 0 ≤ p 1 ∧ ∃ t ∈ Ioo 0 θ, InWedge θ f t (p 0) (p 1))
    (hne : (C ∩ Uo θ φ ψ f).Nonempty) : C ⊆ Uo θ φ ψ f :=
  hC.subset_of_closure_inter_subset H.isOpen_Uo hne fun p hp => by
    obtain ⟨h0, t, ht, hw⟩ := hW p hp.2
    exact H.mem_Uo_of_closure hp.1 h0 ht hw

/-- Two points of one wedge, both above the floor: if one is in `Uo`, so is the other. -/
theorem mem_Uo_of_link {t x y x' y' : ℝ} (ht : t ∈ Ioo 0 θ) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hw : InWedge θ f t x y) (hw' : InWedge θ f t x' y') (hU : pt x y ∈ Uo θ φ ψ f) :
    pt x' y' ∈ Uo θ φ ψ f := by
  set g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s => pt ((1 - s) * x + s * x') ((1 - s) * y + s * y') with hg
  have hgc : Continuous g := continuous_pt (by fun_prop) (by fun_prop)
  have hC : IsPreconnected (g '' Icc 0 1) := isPreconnected_Icc.image _ hgc.continuousOn
  have hsub := H.subset_Uo hC (fun p hp => by
    obtain ⟨s, hs, rfl⟩ := hp
    simp only [hg, pt_zero, pt_one]
    exact ⟨by nlinarith [hs.1, hs.2], t, ht, ThreeSofa.Valid3.inWedge_segment hs hw hw'⟩)
    ⟨pt x y, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hg]⟩, hU⟩
  have := hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  simpa [hg] using this


/-! ### The phase-I wedges (proof of Proposition 13.3.5, "Which side of the arc?") -/

/-- On phase I the D-tail is the circular arc `E_D(t) = E_D(0) + (sin t, 1 - cos t)/2`, of radius
`1/2` (`ρ_β = 1/2`). -/
theorem ED_phaseI {t : ℝ} (ht : t ∈ Icc 0 φ) :
    ED1 θ f t = ED1 θ f 0 + sin t / 2 ∧ ED2 θ f t = (1 - cos t) / 2 := by
  have htθ : t ≤ θ := ht.2.trans (by linarith [H.hφm, H.hφ])
  obtain ⟨h1, h2⟩ := H.D.ED_diff le_rfl ht.1 htθ
  have e : ∀ w : ℝ → ℝ, ∫ r in (0 : ℝ)..t, (1 - rhoB θ φ ψ f r) * w r =
      ∫ r in (0 : ℝ)..t, 1 / 2 * w r :=
    fun w => integral_congr_Ioo ht.1 fun r hr => by rw [H.D.rhoB_I (hr.2.trans_le ht.2)]; ring
  rw [e cos, intervalIntegral.integral_const_mul, integral_cos, sin_zero] at h1
  rw [e sin, intervalIntegral.integral_const_mul, integral_sin, cos_zero, H.ED2_zero] at h2
  constructor <;> linarith

omit H in
/-- `E_D(t)` lies on the inner `β`-wall of `L_t`. -/
theorem bval_ED_self (t : ℝ) : bval θ f t (ED1 θ f t) (ED2 θ f t) = -1 := by
  rw [bval_sub θ f t _ _ (Cb1 θ f t) (Cb2 θ f t), bval_Cb_self]
  simp only [ED1, ED2]
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq t

/-- **A wedge of phase I that reaches the floor meets `Uo` on the floor** (proof of
Proposition 13.3.5: the inner `β`-line of `W(t)`, `0 < t ≤ φ`, is tangent to the circular arc
`E_D(t) = E_D(0) + (sin t, 1 - cos t)/2` and meets the floor at `E_D(0)₁ + tan(t/2)/2`, strictly
between `E_D(0)₁` and `E_D(t)₁`, hence in the open base `b°`). -/
theorem base_I {t : ℝ} (ht0 : 0 < t) (ht : t ≤ φ) (hq : 0 < Q2 θ f t) :
    ∃ x, InWedge θ f t x 0 ∧ pt x 0 ∈ Uo θ φ ψ f := by
  have h0 := H.h0
  have hπ := H.hπ
  have htI : t ∈ Ioo 0 θ := ⟨ht0, by linarith [H.hφm]⟩
  have htπ : t < π / 2 := by linarith [H.hφm]
  set L := Lw θ f t 0
  set R := Rw θ f t 0
  have hLR : L < R := Lw_lt_Rw h0 hπ htI hq
  have hL : L = ED1 θ f t + (0 - ED2 θ f t) * cos t / sin t :=
    Lw_eq_of_bval h0 hπ htI (bval_ED_self t) 0
  obtain ⟨e1, e2⟩ := H.ED_phaseI ⟨ht0.le, ht⟩
  rw [e2, e1] at hL
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], htπ⟩
  have hc1 : cos t < 1 := by
    have := sin_sq_add_cos_sq t
    nlinarith
  have hL0 : ED1 θ f 0 < L := by
    rw [hL]
    have e : sin t / 2 + (0 - (1 - cos t) / 2) * cos t / sin t = (1 - cos t) / (2 * sin t) := by
      field_simp
      linear_combination sin_sq_add_cos_sq t
    rw [add_assoc, e]
    have : 0 < (1 - cos t) / (2 * sin t) := div_pos (by linarith) (by linarith)
    linarith
  have hLe : L < ED1 θ f t := by
    rw [hL, e1]
    have : 0 < (1 - cos t) / 2 * cos t / sin t := div_pos (mul_pos (by linarith) hc) hs
    have e : (0 - (1 - cos t) / 2) * cos t / sin t = -((1 - cos t) / 2 * cos t / sin t) := by ring
    rw [e]
    linarith
  have hex := H.ED1_lt_x0 ⟨ht0.le, ht.trans H.hφψ.le⟩
  have hσ0 := H.σL_zero
  have hED0 := H.ED_zero.1
  have hMid := H.Mid_eq
  have hℓ := H.hℓ
  have hn' := H.n2 t htI _ (H.σL_mirror_mem_sigma ⟨le_rfl, H.H_pos.le⟩)
  simp only [pt_zero, pt_one] at hn'
  set m := (L + R) / 2
  have hmw : InWedge θ f t m 0 :=
    (inWedge_iff_slice h0 hπ htI m 0).2 ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hmR : m < Mid θ f - SigmaData.σL θ f φ ψ 0 := by
    by_contra hle
    push Not at hle
    refine hn' ((inWedge_iff_slice h0 hπ htI _ 0).2 ⟨?_, ?_⟩)
    · rw [hσ0, hMid]; linarith
    · simp only [m] at hle; linarith
  refine ⟨m, hmw, ?_⟩
  simp only [Uo, mem_ofPred_eq, pt_zero, pt_one]
  rw [Lne_eq ⟨le_rfl, H.H_pos.le⟩]
  refine ⟨H.H_pos, ?_, hmR⟩
  rw [hσ0, ← hED0]
  simp only [m]
  linarith

/-! ### The core wedges -/

theorem Q2_core_pos {κ : ℝ} (hκ : κ ∈ Icc φ (θ - φ)) : 0 < Q2 θ f κ := (H.rectQ hκ).2.1

theorem continuousOn_coreMid : ContinuousOn (coreMid θ f) (Icc φ (θ - φ)) := by
  have hQ1 : Continuous (Q1 θ f) := continuous_Q1 H.hf
  have hQ2 : Continuous (Q2 θ f) := continuous_Q2 H.hf
  have hs : ∀ κ ∈ Icc φ (θ - φ), sin κ ≠ 0 := fun κ hκ =>
    (sin_pos_of_pos_of_lt_pi (by linarith [hκ.1, H.hφ]) (by linarith [hκ.2, H.hπ, H.hφ])).ne'
  have hs' : ∀ κ ∈ Icc φ (θ - φ), sin (θ - κ) ≠ 0 := fun κ hκ =>
    (sin_pos_of_pos_of_lt_pi (by linarith [hκ.2, H.hφ]) (by linarith [hκ.1, H.hπ,
      H.hφ])).ne'
  unfold coreMid Lw Rw
  refine ContinuousOn.div_const (ContinuousOn.add (hQ1.continuousOn.add ?_)
    (hQ1.continuousOn.sub ?_)) 2
  · exact ContinuousOn.div (Continuous.continuousOn (by fun_prop)) continuous_sin.continuousOn hs
  · exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) hs'

theorem coreMid_mem {κ : ℝ} (hκ : κ ∈ Icc φ (θ - φ)) :
    InWedge θ f κ (coreMid θ f κ) (Q2 θ f κ / 2) := by
  have hq := H.Q2_core_pos hκ
  have hκI : κ ∈ Ioo 0 θ := ⟨by linarith [hκ.1, H.hφ], by linarith [hκ.2, H.hφ]⟩
  have hLR := Lw_lt_Rw (f := f) H.h0 H.hπ hκI (y := Q2 θ f κ / 2) (by linarith)
  exact (inWedge_iff_slice H.h0 H.hπ hκI _ _).2 ⟨by unfold coreMid; linarith,
    by unfold coreMid; linarith⟩

omit H in
theorem coreMid_half : coreMid θ f (θ / 2) = Q1 θ f (θ / 2) := by
  unfold coreMid Lw Rw
  rw [show θ - θ / 2 = θ / 2 by ring]
  ring

/-- **The core wedges all meet `Uo`** (proof of Proposition 13.3.5: along the core the apex is on
the open arc of `Σ`, the wedges vary continuously, and `W(θ/2)` contains the axis below the
apex). -/
theorem coreMid_Uo {κ : ℝ} (hκ : κ ∈ Icc φ (θ - φ)) :
    pt (coreMid θ f κ) (Q2 θ f κ / 2) ∈ Uo θ φ ψ f := by
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun κ => pt (coreMid θ f κ) (Q2 θ f κ / 2) with hg
  have hgc : ContinuousOn g (Icc φ (θ - φ)) := by
    have h := H.continuousOn_coreMid
    have hq := continuous_Q2 (θ := θ) H.hf
    simp only [hg, pt]
    fun_prop
  have hC : IsPreconnected (g '' Icc φ (θ - φ)) := isPreconnected_Icc.image _ hgc
  have hm : θ / 2 ∈ Icc φ (θ - φ) := ⟨H.hφm.le, H.m_lt_χ.le⟩
  have hH := H.H_pos
  have hmU : g (θ / 2) ∈ Uo θ φ ψ f := by
    simp only [hg, Uo, mem_ofPred_eq, pt_zero, pt_one, coreMid_half]
    have hy : Q2 θ f (θ / 2) / 2 ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨by linarith, by linarith⟩
    rw [Lne_eq hy]
    have := H.σL_lt ⟨hy.1, by linarith⟩
    rw [H.Mid_eq]
    exact ⟨by linarith, this, by linarith⟩
  have hsub := H.subset_Uo hC (fun p hp => by
    obtain ⟨κ', hκ', rfl⟩ := hp
    simp only [hg, pt_zero, pt_one]
    exact ⟨by linarith [H.Q2_core_pos hκ'], κ', ⟨by linarith [hκ'.1, H.hφ],
      by linarith [hκ'.2, H.hφ]⟩, H.coreMid_mem hκ'⟩) ⟨_, ⟨θ / 2, hm, rfl⟩, hmU⟩
  exact hsub ⟨κ, hκ, rfl⟩

/-! ### Every wedge above the floor lies in `N ∪ b°` -/

theorem wedge_Uo_left {t x y : ℝ} (ht : t ∈ Icc 0 θ) (htχ : t ≤ θ - φ) (hy : 0 ≤ y)
    (hw : InWedge θ f t x y) : pt x y ∈ Uo θ φ ψ f := by
  have h0 := H.h0
  have hπ := H.hπ
  rcases ht.1.eq_or_lt with h | ht0
  · exact absurd hw (not_inWedge_ends h0 hπ H.hf (Or.inl h.symm) hy)
  have htI : t ∈ Ioo 0 θ := ⟨ht0, by linarith [H.hφ]⟩
  have hq : y < Q2 θ f t := lt_Q2_of_inWedge h0 hπ ht hw
  rcases le_total t φ with h | h
  · obtain ⟨x', hw', hU⟩ := H.base_I ht0 h (by linarith)
    exact H.mem_Uo_of_link htI le_rfl hy hw' hw hU
  · have hκ : t ∈ Icc φ (θ - φ) := ⟨h, htχ⟩
    exact H.mem_Uo_of_link htI (by linarith [H.Q2_core_pos hκ]) hy (H.coreMid_mem hκ) hw
      (H.coreMid_Uo hκ)

/-- **Every open wedge above the floor lies in `Uo`** (Proposition 13.3.5, "Which side of the
arc?"), for every `t ∈ [0, θ]`. -/
theorem wedge_Uo {t x y : ℝ} (ht : t ∈ Icc 0 θ) (hy : 0 ≤ y) (hw : InWedge θ f t x y) :
    pt x y ∈ Uo θ φ ψ f := by
  rcases le_total t (θ - φ) with h | h
  · exact H.wedge_Uo_left ht h hy hw
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hw' : InWedge θ f (θ - t) (Mid θ f - x) y := (inWedge_mirror H.hf t x y).1 hw
    have := H.wedge_Uo_left ht' (by linarith [H.hφm]) hy hw'
    simp only [Uo, mem_ofPred_eq, pt_zero, pt_one] at this ⊢
    exact ⟨this.1, by linarith [this.2.2], by linarith [this.2.1]⟩

/-- **Every open wedge above the floor lies in `N ∪ b°`** (proof of Proposition 13.3.5). -/
theorem wedge_niche {t x y : ℝ} (ht : t ∈ Icc 0 θ) (hy : 0 ≤ y) (hw : InWedge θ f t x y) :
    pt x y ∈ niche θ φ ψ f := by
  have h := H.wedge_Uo ht hy hw
  simp only [Uo, mem_ofPred_eq, pt_zero, pt_one] at h
  have hyI : y ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨hy, h.1.le⟩
  rw [Lne_eq hyI] at h
  simp only [niche, Obtuse.PatternI.nicheOf, mem_ofPred_eq, pt_zero, pt_one]
  exact ⟨hy, h⟩

/-! ### The sofa `S = K \ (N ∪ b°)` -/

/-- **`S` lies in every hallway**: `S ⊆ G_θ = sofaOfArm θ f`. -/
theorem sofa_subset : sofa θ φ ψ f ⊆ sofaOfArm θ f := by
  intro p hp
  rw [mem_sofaOfArm_iff' H.h0 H.hs.ne' H.hf]
  refine ⟨hp.1, fun t ht hw => hp.2 ?_⟩
  have := H.wedge_niche ht hp.1.1 hw
  rwa [Obtuse.PatternI.pt_eta'] at this

theorem sofa_eq_diff_Uo : sofa θ φ ψ f = cap θ f \ Uo θ φ ψ f := by
  ext p
  simp only [sofa, niche, Set.mem_sdiff, Obtuse.PatternI.nicheOf, Uo, mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun ⟨hH, hl, hr⟩ => hn ⟨hc.1, hH, ?_, ?_⟩⟩
    · rwa [Lne_eq ⟨hc.1, hH.le⟩] at hl
    · rwa [Lne_eq ⟨hc.1, hH.le⟩] at hr
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun ⟨h0, hH, hl, hr⟩ => hn ⟨hH, ?_, ?_⟩⟩
    · rwa [Lne_eq ⟨h0, hH.le⟩]
    · rwa [Lne_eq ⟨h0, hH.le⟩]

theorem isClosed_sofa : IsClosed (sofa θ φ ψ f) := by
  rw [H.sofa_eq_diff_Uo]
  exact H.D.isCompact_cap.isClosed.sdiff H.isOpen_Uo

theorem isCompact_sofa : IsCompact (sofa θ φ ψ f) :=
  H.D.isCompact_cap.of_isClosed_subset H.isClosed_sofa Set.sdiff_subset

theorem mem_sofa_iff (x y : ℝ) :
    pt x y ∈ sofa θ φ ψ f ↔ InCap θ f x y ∧
      ¬ (y < Q2 θ f (θ / 2) ∧ SigmaData.σL θ f φ ψ y < x ∧ x < Mid θ f - SigmaData.σL θ f φ ψ y) := by
  simp only [sofa, niche, Set.mem_sdiff, Obtuse.PatternI.nicheOf, mem_ofPred_eq, pt_zero, pt_one]
  constructor
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun h => hn ⟨hc.1, h⟩⟩
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun h => hn h.2⟩

/-- The rectangle `[x₀ - ℓ, x₀ + ℓ] × [0, 1]` lies in the cap (Lemma 13.3.3). -/
theorem rect_mem {x y : ℝ}
    (hx : x ∈ Icc (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f'))
    (hy : y ∈ Icc (0 : ℝ) 1) : pt x y ∈ cap θ f := by
  obtain ⟨-, -, -, -, -, -, hR⟩ := H.D.lemma_13_3_3 H.hρ H.hℓ0
  exact hR ⟨by simpa [ell] using hx, by simpa using hy⟩

theorem rect_inCap {x y : ℝ}
    (hx : x ∈ Icc (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f'))
    (hy : y ∈ Icc (0 : ℝ) 1) : InCap θ f x y := by
  have := H.rect_mem hx hy
  simpa only [cap, mem_ofPred_eq, pt_zero, pt_one] using this

theorem sofa_reflect {x y : ℝ} (h : pt x y ∈ sofa θ φ ψ f) :
    pt (Mid θ f - x) y ∈ sofa θ φ ψ f := by
  rw [H.mem_sofa_iff] at h ⊢
  obtain ⟨hc, hn⟩ := h
  exact ⟨H.D.cap_reflect hc, fun ⟨c1, c2, c3⟩ => hn ⟨c1, by linarith, by linarith⟩⟩

theorem top_mem : pt (Q1 θ f (θ / 2)) 1 ∈ sofa θ φ ψ f := by
  rw [H.mem_sofa_iff]
  exact ⟨H.rect_inCap ⟨by linarith [H.hℓ], by linarith [H.hℓ]⟩ ⟨zero_le_one, le_rfl⟩,
    fun h => by linarith [h.1, H.H_lt_one]⟩

/-- A point of `S` left of the axis is joined to `(x₀, 1)` inside `S`, by a horizontal segment
to the left side of the rectangle, a segment to its upper left corner, and the top edge. -/
theorem exists_conn_left {x y : ℝ} (hm : pt x y ∈ sofa θ φ ψ f) (hx : x ≤ Q1 θ f (θ / 2)) :
    ∃ C ⊆ sofa θ φ ψ f, IsPreconnected C ∧ pt x y ∈ C ∧ pt (Q1 θ f (θ / 2)) 1 ∈ C := by
  set x₀ := Q1 θ f (θ / 2)
  set a := x₀ - ell θ f f'
  have hℓ := H.hℓ
  have hMid := H.Mid_eq
  obtain ⟨hc, hn⟩ := (H.mem_sofa_iff x y).1 hm
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.1⟩
  set x' := min x a
  have hx'x : x' ≤ x := min_le_left _ _
  have hx'a : x' ≤ a := min_le_right _ _
  have hx'c : pt x' y ∈ cap θ f := by
    rcases le_total x a with h | h
    · rw [show x' = x from min_eq_left h]; exact hm.1
    · rw [show x' = a from min_eq_right h]
      exact H.rect_mem ⟨le_rfl, by linarith⟩ hy
  have ha1 : pt a 1 ∈ cap θ f := H.rect_mem ⟨le_rfl, by linarith⟩ ⟨zero_le_one, le_rfl⟩
  have hx1 : pt x₀ 1 ∈ cap θ f := H.rect_mem ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩
  set A := segment ℝ (pt x y) (pt x' y)
  set B := segment ℝ (pt x' y) (pt a 1)
  set D := segment ℝ (pt a 1) (pt x₀ 1)
  have hAB : pt x' y ∈ A ∩ B := ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have hBD : pt a 1 ∈ B ∩ D := ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  refine ⟨A ∪ B ∪ D, ?_, (((convex_segment _ _).isPreconnected.union _ hAB.1 hAB.2
    (convex_segment _ _).isPreconnected).union _ (Or.inr hBD.1) hBD.2
    (convex_segment _ _).isPreconnected), Or.inl (Or.inl (left_mem_segment _ _ _)),
    Or.inr (right_mem_segment _ _ _)⟩
  rintro r ((hr | hr) | hr)
  · have hrc := (convex_cap θ f).segment_subset hm.1 hx'c hr
    obtain ⟨α, β, hα, hβ, hαβ, h0, h1⟩ := segment_coord' hr
    simp only [pt_zero, pt_one] at h0 h1
    rw [← Obtuse.PatternI.pt_eta' r, H.mem_sofa_iff]
    refine ⟨hrc, fun ⟨c1, c2, c3⟩ => hn ?_⟩
    have hr1 : r 1 = y := by rw [h1]; linear_combination y * hαβ
    have hr0 : r 0 ≤ x := by
      rw [h0, show α = 1 - β by linarith]; nlinarith [mul_nonneg hβ (sub_nonneg.2 hx'x)]
    rw [hr1] at c1 c2 c3
    have := H.σL_lt ⟨hy.1, c1⟩
    exact ⟨c1, by linarith, by linarith⟩
  · have hrc := (convex_cap θ f).segment_subset hx'c ha1 hr
    obtain ⟨α, β, hα, hβ, hαβ, h0, h1⟩ := segment_coord' hr
    simp only [pt_zero, pt_one] at h0 h1
    rw [← Obtuse.PatternI.pt_eta' r, H.mem_sofa_iff]
    refine ⟨hrc, fun ⟨c1, c2, c3⟩ => ?_⟩
    have hr0 : r 0 ≤ a := by
      rw [h0, show β = 1 - α by linarith]; nlinarith [mul_nonneg hα (sub_nonneg.2 hx'a)]
    have := H.σL_ge ⟨hrc.1, c1.le⟩
    linarith
  · have hrc := (convex_cap θ f).segment_subset ha1 hx1 hr
    obtain ⟨α, β, hα, hβ, hαβ, h0, h1⟩ := segment_coord' hr
    simp only [pt_zero, pt_one] at h0 h1
    rw [← Obtuse.PatternI.pt_eta' r, H.mem_sofa_iff]
    refine ⟨hrc, fun ⟨c1, c2, c3⟩ => ?_⟩
    have hr1 : r 1 = 1 := by rw [h1]; linear_combination hαβ
    rw [hr1] at c1
    linarith [H.H_lt_one]

/-- **`S` is connected** (Proposition 13.3.5). -/
theorem isConnected_sofa : IsConnected (sofa θ φ ψ f) := by
  refine ⟨⟨_, H.top_mem⟩, isPreconnected_of_forall (pt (Q1 θ f (θ / 2)) 1) fun p hp => ?_⟩
  rw [← Obtuse.PatternI.pt_eta' p] at hp ⊢
  rcases le_or_gt (p 0) (Q1 θ f (θ / 2)) with hx | hx
  · obtain ⟨C, hC, hCc, hpC, h0C⟩ := H.exists_conn_left hp hx
    exact ⟨C, hC, h0C, hpC, hCc⟩
  · have hp' := H.sofa_reflect hp
    obtain ⟨C, hC, hCc, hpC, h0C⟩ := H.exists_conn_left hp' (by rw [H.Mid_eq]; linarith)
    set R := fun q : EuclideanSpace ℝ (Fin 2) => pt (Mid θ f - q 0) (q 1)
    have hRc : Continuous R := by simp only [R, pt]; fun_prop
    refine ⟨R '' C, ?_, ⟨_, h0C, ?_⟩, ⟨_, hpC, ?_⟩, hCc.image _ hRc.continuousOn⟩
    · rintro _ ⟨q, hq, rfl⟩
      have := H.sofa_reflect (x := q 0) (y := q 1) (by rw [Obtuse.PatternI.pt_eta']; exact hC hq)
      exact this
    · simp only [R, pt_zero, pt_one, H.Mid_eq]; congr 1; ring
    · simp only [R, pt_zero, pt_one]; congr 1; ring

end Hyp

end AngledSofa.Ch13.P1335
