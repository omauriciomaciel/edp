"""Gráficos das soluções."""
from sympy.plotting import plot, plot3d

from .parsing import t, x, y


def superficie(u, xlim=(-5, 5), ylim=(-5, 5), var=y, **kw):
    """Superfície z = u(x, var), com var = y (padrão) ou t. kw vai para plot3d."""
    kw.setdefault('zlabel', f'$u(x, {var})$')
    return plot3d(u, (x, *xlim), (var, *ylim), **kw)


def instantes(u, ts, xlim=(-5, 5), **kw):
    """Curvas u(x, t) para cada t em ts, no mesmo gráfico. kw vai para plot."""
    kw.setdefault('ylabel', '$u(x, t)$')
    # eixo vertical à esquerda das curvas, com folga para os rótulos não se tocarem
    borda = xlim[0] - 0.05*(xlim[1] - xlim[0])
    kw.setdefault('axis_center', (borda, 0))
    kw.setdefault('xlim', (borda, xlim[1]))
    return plot(*[(u.subs(t, ti), (x, *xlim), f'$t = {ti}$') for ti in ts], legend=True, **kw)
