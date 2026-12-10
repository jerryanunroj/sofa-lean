/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import SofaStatement.Challenge

/-!
# Gerver's formulas with the constants as arguments

Adapted from Google DeepMind's `FormalConjectures/Wikipedia/MovingSofa.lean`
(commit 07633450). Passing all four parameters explicitly separates the formulas from
the upstream existence and uniqueness proof. The optional bridge checks the formulas
by definitional equality against the pinned file.
-/

noncomputable section
namespace AngledSofa.GerverFormula
open Real

def ABφθSpec (A B φ θ : ℝ) : Prop :=
  0 ≤ φ ∧ φ ≤ θ ∧ θ ≤ π / 4 ∧ 0 ≤ A ∧ 0 ≤ B ∧
  A * (θ.cos - φ.cos) - 2 * B * φ.sin
    + (θ - φ - 1) * θ.cos - θ.sin + φ.cos + φ.sin = 0 ∧
  A * (3 * θ.sin + φ.sin) - 2 * B * φ.cos
    + 3 * (θ - φ - 1) * θ.sin + 3 * θ.cos - φ.sin + φ.cos = 0 ∧
  A * φ.cos - (φ.sin + 1 / 2 - φ.cos / 2 + B * φ.sin) = 0 ∧
  (A + π / 2 - φ - θ) - (B - (θ - φ) * (1 + A) / 2 - (θ - φ)^2 / 4) = 0

def tupleSpec (c : ℝ × ℝ × ℝ × ℝ) : Prop := ABφθSpec c.1 c.2.1 c.2.2.1 c.2.2.2

def constants : ℝ × ℝ × ℝ × ℝ := Classical.epsilon tupleSpec

variable (A B φ θ : ℝ)

def r (α : ℝ) : ℝ :=
  if α ≤ φ then
    1 / 2
  else if α ≤ θ then
    (1 + A + α - φ) / 2
  else if α ≤ π / 2 - θ then
    A + α - φ
  else if α ≤ π / 2 - φ then
    B - (π / 2 - α - φ) * (1 + A) / 2 - (π / 2 - α - φ) ^ 2 / 4
  else
    0

def y (α : ℝ) : ℝ :=
  ∫ t in α..π / 2 - φ, r A B φ θ t * t.sin

def x (α : ℝ) : ℝ :=
  1 - ∫ t in α..π / 2 - φ, r A B φ θ t * t.cos

def p (α : ℝ) : ℝ² :=
  !₂[if α ≤ φ
      then α.cos - 1
      else x A B φ θ (π / 2 - α) * α.cos + y A B φ θ (π / 2 - α) * α.sin - 1,
    if α ≤ π / 2 - φ
      then y A B φ θ α * α.cos - (4 * x A B φ θ 0 - 2 - x A B φ θ α) * α.sin - 1
      else -(4 * x A B φ θ 0 - 3) * α.sin - 1]

def sofa : Set ℝ² := sofaOfRotateTranslatePath (π / 2)
  (p constants.1 constants.2.1 constants.2.2.1 constants.2.2.2)

end AngledSofa.GerverFormula
