module

public import EDP.Calor.SeparacaoVariaveis
public import Mathlib.Tactic.Ring

/-! # Ex01 - Dado inicial com dois modos

Resolução: `notebooks/03_calor/01_separacao_variaveis.ipynb`, Ex01.

`u_t = u_xx` em `[0, 1]`, `u = 0` nos extremos, `f = sin πx + ½ sin 3πx`. A solução
é a série de senos com `a_n = nπ` e só os coeficientes `b_1 = 1` e `b_3 = 1/2`, que
fica igual à forma do notebook, `e^{-π²t} sin πx + ½ e^{-9π²t} sin 3πx`.
-/

open Real

public section

namespace EDP.Calor

/-- Coeficientes de seno de `f`: só os modos 1 e 3. -/
noncomputable def ex01b (n : ℕ) : ℝ := if n = 1 then 1 else if n = 3 then 1 / 2 else 0

theorem ex01_forma (x t : ℝ) :
    serieSeno 1 0 0 (fun n => n * π) ex01b 4 x t
      = exp (-(π ^ 2) * t) * sin (π * x) + 1 / 2 * exp (-(9 * π ^ 2) * t) * sin (3 * π * x) := by
  have h0 : ex01b 0 = 0 := by simp [ex01b]
  have h1 : ex01b 1 = 1 := by simp [ex01b]
  have h2 : ex01b 2 = 0 := by simp [ex01b]
  have h3 : ex01b 3 = 1 / 2 := by simp [ex01b]
  rw [serieSeno]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring_nf

theorem ex01_calor (x t : ℝ) :
    deriv (fun t => serieSeno 1 0 0 (fun n => n * π) ex01b 4 x t) t
      = 1 * deriv (fun x => deriv (fun x => serieSeno 1 0 0 (fun n => n * π) ex01b 4 x t) x) x :=
  serieSeno_calor 1 0 0 _ ex01b 4 x t

theorem ex01_esquerda (t : ℝ) : serieSeno 1 0 0 (fun n => n * π) ex01b 4 0 t = 0 :=
  serieSeno_esquerda 1 0 0 _ ex01b 4 t

theorem ex01_direita (t : ℝ) : serieSeno 1 0 0 (fun n => n * π) ex01b 4 1 t = 0 := by
  simpa using serieSeno_direita 1 0 0 (fun n => n * π) ex01b 4 (L := 1) (fun _ => mul_one _) t

theorem ex01_inicial (x : ℝ) :
    serieSeno 1 0 0 (fun n => n * π) ex01b 4 x 0 = sin (π * x) + 1 / 2 * sin (3 * π * x) := by
  rw [ex01_forma]
  simp

end EDP.Calor
