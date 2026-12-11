module

public import EDP.Basico
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

/-! # Ex05 - Só u_y

Resolução: `notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb`, Ex05.

O notebook acha `u(x, y) = x²y + y³/3 + F(x)` para `u_y = x² + y²`, com `F`
arbitrária (o valor de `u` na reta `y = 0`). Aqui se prova que essa `u` satisfaz a
EDP para qualquer `F`, sem precisar que `F` seja derivável.
-/

public section

namespace EDP.PrimeiraOrdem

theorem ex05 (F : ℝ → ℝ) (x y : ℝ) :
    deriv (fun y => x ^ 2 * y + y ^ 3 / 3 + F x) y = x ^ 2 + y ^ 2 := by
  have p : HasDerivAt (fun y : ℝ => y ^ 3) (((3 : ℕ) : ℝ) * y ^ 2) y := hasDerivAt_pow 3 y
  have h : HasDerivAt (fun y => x ^ 2 * y + y ^ 3 / 3 + F x) (x ^ 2 + ((3 : ℕ) : ℝ) * y ^ 2 / 3) y :=
    ((linear (x ^ 2) y).add (p.div_const 3)).add_const (F x)
  rw [h.deriv]
  ring

theorem ex05_inicial (F : ℝ → ℝ) (s : ℝ) :
    (fun x y : ℝ => x ^ 2 * y + y ^ 3 / 3 + F x) s 0 = F s := by
  simp

end EDP.PrimeiraOrdem
