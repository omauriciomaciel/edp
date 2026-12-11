module

public import EDP.Basico
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Ring

/-! # Ex03 - Rotação

Resolução: `notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb`, Ex03.

O notebook acha `u(x, y) = 2√(x² + y²) + 2y²` para `-y u_x + x u_y = 4xy` com
`u(s, 0) = 2s`. Aqui se prova que essa `u` satisfaz a EDP fora da origem, onde a
raiz não é derivável, e a condição inicial para `s ≥ 0`.
-/

public section

namespace EDP.PrimeiraOrdem

theorem ex03 (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    -y * deriv (fun x => 2 * Real.sqrt (x ^ 2 + y ^ 2) + 2 * y ^ 2) x
      + x * deriv (fun y => 2 * Real.sqrt (x ^ 2 + y ^ 2) + 2 * y ^ 2) y = 4 * x * y := by
  have px : HasDerivAt (fun x : ℝ => x ^ 2) (((2 : ℕ) : ℝ) * x ^ 1) x := hasDerivAt_pow 2 x
  have py : HasDerivAt (fun y : ℝ => y ^ 2) (((2 : ℕ) : ℝ) * y ^ 1) y := hasDerivAt_pow 2 y
  have hx : HasDerivAt (fun x => 2 * Real.sqrt (x ^ 2 + y ^ 2) + 2 * y ^ 2)
      (2 * (((2 : ℕ) : ℝ) * x ^ 1 / (2 * Real.sqrt (x ^ 2 + y ^ 2)))) x :=
    (((px.add_const (y ^ 2)).sqrt h).const_mul 2).add_const (2 * y ^ 2)
  have hy : HasDerivAt (fun y => 2 * Real.sqrt (x ^ 2 + y ^ 2) + 2 * y ^ 2)
      (2 * (((2 : ℕ) : ℝ) * y ^ 1 / (2 * Real.sqrt (x ^ 2 + y ^ 2))) + 2 * (((2 : ℕ) : ℝ) * y ^ 1)) y :=
    (((py.const_add (x ^ 2)).sqrt h).const_mul 2).add (py.const_mul 2)
  rw [hx.deriv, hy.deriv]
  ring

theorem ex03_inicial {s : ℝ} (hs : 0 ≤ s) :
    (fun x y : ℝ => 2 * Real.sqrt (x ^ 2 + y ^ 2) + 2 * y ^ 2) s 0 = 2 * s := by
  simp [Real.sqrt_sq hs]

end EDP.PrimeiraOrdem
