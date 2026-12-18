"""Compute continuous witness proposals. The integer tests decide acceptance."""

import cvxpy as cp
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import coo_matrix


def retained(c):
    """Return eight positive modes of the centered Gram table, or fewer if necessary."""
    row = c.mean(axis=0)
    gram = -.5 * (c - row[:, None] - row[None, :] + row.mean())
    values, vectors = np.linalg.eigh(gram)
    return vectors[:, -8:] * np.sqrt(np.maximum(values[-8:], 0))


def spread(c, z):
    """Minimize residual width over all diagonal shifts for fixed coordinates."""
    n = len(c)
    base = -.5 * c - z @ z.T
    p, d, width = cp.Variable(n), cp.Variable(n), cp.Variable()
    lifted = cp.reshape(p, (n, 1), order="F") @ np.ones((1, n))
    residual = base + (lifted + lifted.T) / 2 + cp.diag(d)
    problem = cp.Problem(cp.Minimize(width), [residual >> 0, width * np.eye(n) >> residual])
    problem.solve(solver=cp.SCS, eps=1e-4, max_iters=2500)
    if problem.status not in {cp.OPTIMAL, cp.OPTIMAL_INACCURATE}:
        raise RuntimeError(f"Diagonal shift failed with status {problem.status}")
    # Recompute both widths on the zero-sum subspace.
    basis, _ = np.linalg.qr(np.eye(n)[:, 1:] - np.eye(n)[:, [0]])
    before = np.linalg.eigvalsh(basis.T @ base @ basis)
    after = np.linalg.eigvalsh(basis.T @ (base + np.diag(d.value)) @ basis)
    return p.value, d.value, {
        "width_before": float(np.ptp(before)),
        "width_after": float(np.ptp(after)),
        "width_objective": float(width.value),
        "iterations": int(problem.solver_stats.num_iters),
        "status": problem.status,
    }


def signs(n, left, right):
    """Return +1 across the clean cut, -1 within it and zero elsewhere."""
    labels = np.zeros(n)
    labels[left], labels[right] = 1, -1
    sign = -np.outer(labels, labels)
    np.fill_diagonal(sign, 0)
    return sign


def margin_lp(c, sign):
    """Maximize the smallest signed residual over the two sides."""
    n = len(c)
    i, j = np.nonzero(np.triu(sign))
    row = np.arange(len(i))
    scale = sign[i, j]
    a = coo_matrix((np.r_[scale, scale, np.ones(len(i))],
                    (np.tile(row, 3), np.r_[i, j, np.full(len(i), n)])),
                   shape=(len(i), n + 1)).tocsr()
    fit = linprog(np.r_[np.zeros(n), -1], A_ub=a, b_ub=scale * c[i, j],
                  bounds=(None, None), method="highs")
    if not fit.success:
        raise RuntimeError(fit.message)
    return fit.x[:-1], float(fit.x[-1])


def star_rows(c, city, best):
    """Use both orientations and every partner for the best true star of each edge."""
    a, b = np.nonzero(np.triu(best > 0))
    x = city[a, b]
    row, y = np.nonzero(np.all(np.arange(len(c))[:, None, None] !=
                               np.stack([a, b, x])[None, :, :], axis=1).T)
    a, b, x = a[row], b[row], x[row]
    a, b, x, y = np.tile(a, 2), np.tile(b, 2), np.r_[x, y], np.r_[y, x]
    gain = c[a, b] + c[x, y] - c[a, x] - c[b, y]
    return a, b, x, y, gain


def loss_gradient(w, c, sign, target, rows):
    """Return the joint residual and margin loss with its analytic gradient."""
    n = len(c)
    p, d, z = w[:n], w[n:2*n], w[2*n:].reshape(n, -1)
    residual = c - p[:, None] - p[None, :]
    gram = z @ z.T
    error = -.5 * residual + np.diag(d) - gram
    # Scale the residual loss so a few failed margins remain visible.
    value = .5 * np.sum(error**2) / n
    derivative = error / n
    grad_p = derivative.sum(axis=1)
    grad_d = np.diag(derivative)
    grad_z = -2 * derivative @ z
    miss = np.maximum(target - sign * residual, 0) * np.abs(sign)
    value += .5 * np.sum(miss**2)
    grad_p += 2 * (sign * miss).sum(axis=1)
    a, b, x, y, gain = rows
    shortfall = np.maximum(.6 * gain + 2 * (gram[a, b] + gram[x, y]
                                            - gram[a, x] - gram[b, y]), 0)
    value += .5 * (shortfall @ shortfall)
    for i, j, factor in ((a, b, 2), (x, y, 2), (a, x, -2), (b, y, -2)):
        g = np.bincount(i*n+j, weights=shortfall, minlength=n*n).reshape(n, n)
        grad_z += factor * ((g + g.T) @ z)
    return float(value), np.r_[grad_p, grad_d, grad_z.ravel()]


def optimize(c, p, d, z, sign, margin, rows):
    """Fit the potentials, diagonal and eight coordinates with L-BFGS."""
    start = np.r_[p, d, z.ravel()]
    args = c, sign, max(margin * .5, .0001), rows
    initial = loss_gradient(start, *args)[0]
    fit = minimize(loss_gradient, start, args=args, jac=True, method="L-BFGS-B",
                   options={"maxiter": 250})
    n = len(c)
    if not np.isfinite(fit.x).all() or fit.fun > initial + 1e-9:
        raise RuntimeError("Invalid margin fit")
    return fit.x[:n], fit.x[n:2*n], fit.x[2*n:].reshape(z.shape), {
        "loss_before": initial, "loss_after": float(fit.fun),
        "iterations": int(fit.nit), "converged": bool(fit.success),
    }
