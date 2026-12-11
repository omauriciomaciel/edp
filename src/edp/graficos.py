"""Gráficos das soluções."""
import numpy as np
from matplotlib.ticker import MaxNLocator
from sympy import cos, latex, lambdify, pi, sin
from sympy.plotting import plot, plot3d, plot3d_parametric_surface

from .laplace import r, theta
from .parsing import t, x, y


def superficie(u, xlim=(-5, 5), ylim=(-5, 5), var=y, **kw):
    """Superfície z = u(x, var), com var = y (padrão) ou t. kw vai para plot3d."""
    kw.setdefault('zlabel', f'$u(x, {var})$')
    return _poucas_marcas(plot3d(u, (x, *xlim), (var, *ylim), show=False, **kw))


def instantes(u, ts, xlim=(-5, 5), **kw):
    """Curvas u(x, t) para cada t em ts, no mesmo gráfico. kw vai para plot."""
    kw.setdefault('ylabel', '$u(x, t)$')
    curvas = [u.subs(t, ti) for ti in ts]
    xlim = tuple(map(float, xlim))  # aceita limites simbólicos, como 2*pi
    # eixos fora das curvas, com folga de 5%, para os rótulos não as cobrirem
    xs = np.linspace(*xlim, 200)
    vals = np.concatenate([np.broadcast_to(lambdify(x, c)(xs), xs.shape) for c in curvas])
    folga_x, folga_y = 0.05*(xlim[1] - xlim[0]), 0.05*(vals.max() - vals.min() or 1)
    esquerda, base = xlim[0] - folga_x, min(vals.min(), 0) - folga_y
    kw.setdefault('axis_center', (esquerda, base))
    kw.setdefault('xlim', (esquerda, xlim[1]))
    kw.setdefault('ylim', (base, vals.max() + folga_y))
    return plot(*[(c, (x, *xlim), f'$t = {latex(ti)}$') for c, ti in zip(curvas, ts)], legend=True, **kw)


def superficie_disco(u, **kw):
    """Superfície z = u(r, θ) sobre o disco unitário. kw vai para plot3d_parametric_surface."""
    kw.setdefault('zlabel', r'$u(r, \theta)$')
    kw.setdefault('xlabel', '$x$')
    kw.setdefault('ylabel', '$y$')
    return _poucas_marcas(plot3d_parametric_surface(r*cos(theta), r*sin(theta), u, (r, 0, 1),
                                                    (theta, -pi, pi), show=False, **kw))


def _poucas_marcas(p):
    """No máximo 5 marcas em x e y, para os rótulos não se sobreporem. O fim de x e o
    começo de y se encontram no mesmo canto: tira essas duas marcas."""
    # ponytail: plot.show() recria a figura; ajusta os eixos nela e deixa o Jupyter exibir
    p.process_series()
    p.ax.xaxis.set_major_locator(MaxNLocator(5, prune='upper'))
    p.ax.yaxis.set_major_locator(MaxNLocator(5, prune='lower'))
    return p
