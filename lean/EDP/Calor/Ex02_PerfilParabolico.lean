module

public import EDP.Calor.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex02 - Perfil parabólico

Resolução: `notebooks/03_calor/01_separacao_variaveis.ipynb`, Ex02.

`u_t = u_xx` em `[0, 1]`, `u = 0` nos extremos, `f = x - x²`. A solução do notebook
é a série de senos com `a_n = nπ` e `b_n = 4(1 - (-1)ⁿ)/(n³π³)`, truncada em 9 modos
(`n < 10`; o termo `n = 0` é nulo). Aqui ela herda a EDP e o contorno.
-/

open Real

public section

namespace EDP.Calor

/-- Coeficientes de seno de `x - x²`. -/
noncomputable def ex02b (n : ℕ) : ℝ := 4 * (1 - (-1) ^ n) / (n ^ 3 * π ^ 3)

theorem ex02_calor (x t : ℝ) :
    deriv (fun t => serieSeno 1 0 0 (fun n => n * π) ex02b 10 x t) t
      = 1 * deriv (fun x => deriv (fun x => serieSeno 1 0 0 (fun n => n * π) ex02b 10 x t) x) x :=
  serieSeno_calor 1 0 0 _ ex02b 10 x t

theorem ex02_esquerda (t : ℝ) : serieSeno 1 0 0 (fun n => n * π) ex02b 10 0 t = 0 :=
  serieSeno_esquerda 1 0 0 _ ex02b 10 t

theorem ex02_direita (t : ℝ) : serieSeno 1 0 0 (fun n => n * π) ex02b 10 1 t = 0 := by
  simpa using serieSeno_direita 1 0 0 (fun n => n * π) ex02b 10 (L := 1) (fun n => mul_one _) t

end EDP.Calor
