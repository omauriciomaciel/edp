module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Ex10 - Linear com termo em u

Resolução: `notebooks/01_primeira_ordem/02_quasilineares.ipynb`, Ex10.

O notebook acha `u(x, y) = x²/y` para `x u_x + y u_y = u` com `u(s, 1) = s²`.
Aqui se prova que essa `u` satisfaz a EDP onde está definida (`y ≠ 0`) e a
condição inicial.
-/

public section

namespace EDP.PrimeiraOrdem

theorem ex10 (x y : ℝ) (hy : y ≠ 0) :
    x * deriv (fun x => x ^ 2 / y) x + y * deriv (fun y => x ^ 2 / y) y = x ^ 2 / y := by
  have hx : HasDerivAt (fun x : ℝ => x ^ 2 / y) (2 * x / y) x := by
    convert (hasDerivAt_pow 2 x).div_const y using 1
    first | (norm_num; ring) | norm_num | (push_cast; ring)
  have hy' : HasDerivAt (fun y : ℝ => x ^ 2 / y) (-(x ^ 2) / y ^ 2) y := by
    convert (hasDerivAt_const y (x ^ 2)).div (hasDerivAt_id' y) hy using 1
    ring
  rw [hx.deriv, hy'.deriv]
  first | (field_simp; ring) | field_simp

theorem ex10_inicial (s : ℝ) : (fun x y : ℝ => x ^ 2 / y) s 1 = s ^ 2 := div_one _

end EDP.PrimeiraOrdem
