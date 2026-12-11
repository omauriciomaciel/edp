module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

/-! # Ex02 - Coeficientes constantes

Resolução: `notebooks/01_primeira_ordem/01_caracteristicas_lineares.ipynb`, Ex02.

O notebook acha `u(x, y) = x³/9` para `3 u_x - 4 u_y = x²` com `u(s, 3s/4) = s³/9`.
Aqui se prova que essa `u` satisfaz a EDP e a condição inicial.
-/

public section

namespace EDP.PrimeiraOrdem

theorem ex02 (x y : ℝ) :
    3 * deriv (fun x => x ^ 3 / 9) x - 4 * deriv (fun _ : ℝ => x ^ 3 / 9) y = x ^ 2 := by
  have hx : HasDerivAt (fun x : ℝ => x ^ 3 / 9) (x ^ 2 / 3) x := by
    convert (hasDerivAt_pow 3 x).div_const 9 using 1
    first | (norm_num; ring) | norm_num | (push_cast; ring)
  rw [hx.deriv, deriv_const]
  ring

theorem ex02_inicial (s : ℝ) : (fun x _ : ℝ => x ^ 3 / 9) s (3 * s / 4) = s ^ 3 / 9 := rfl

end EDP.PrimeiraOrdem
