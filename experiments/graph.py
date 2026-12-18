"""Fit a graph network to synthetic cost tables and strict exchange margins."""

from pathlib import Path

import torch
from torch import nn


class Graph(nn.Module):
    """Predict a gauge, a diagonal, eight coordinates, cut scores and outlier scores."""

    def __init__(self):
        super().__init__()
        self.vertex = nn.Sequential(nn.Linear(3, 24), nn.SiLU(), nn.Linear(24, 16))
        self.fit = nn.Sequential(nn.Linear(32, 24), nn.SiLU(), nn.Linear(24, 3))
        self.cut = nn.Sequential(nn.Linear(24, 24), nn.SiLU(), nn.Linear(24, 16))
        self.outlier = nn.Sequential(nn.Linear(32, 16), nn.SiLU(), nn.Linear(16, 1))
        self.score = nn.Sequential(nn.Linear(48, 24), nn.SiLU(), nn.Linear(24, 1))

    def forward(self, c):
        """Pass messages across the cost graph and pool each candidate cut."""
        n = len(c)
        eye = torch.eye(n, dtype=torch.bool)
        mean = c.mean(1)
        near = c.masked_fill(eye, torch.inf).amin(1)
        h = self.vertex(torch.stack([mean, near, c.amax(1)], 1))
        weights = (-8*c).masked_fill(eye, -torch.inf).softmax(1)
        a, b, scale = self.fit(torch.cat([h, weights @ h], 1)).T
        p = mean - mean.mean()/2 + .05*a
        d = .1*b
        gram = (p[:, None] + p - c)/2 + d.diag()
        values, vectors = torch.linalg.eigh(gram)
        z = vectors[:, -8:] * values[-8:].clamp_min(1e-6).sqrt()
        z = z * (1 + .1*scale[:, None])

        distances, order = c.masked_fill(eye, -1).sort(dim=1, stable=True)
        gaps = distances[:, 3:n-2] - distances[:, 2:n-3]
        sizes = torch.cat([3 + gaps.argmax(1), torch.full((n,), 3)])
        sides = order.argsort(1).repeat(2, 1) < sizes[:, None]
        features = [c.repeat(2, 1), sides.float()]
        for mask in (sides, ~sides):
            edges = mask[:, None, :] & ~eye
            features.extend([c.masked_fill(~edges, torch.inf).amin(2),
                             (c * edges).sum(2) / edges.sum(2),
                             c.masked_fill(~edges, 0).amax(2)])
        local = self.cut(torch.cat([h.expand(2*n, -1, -1), torch.stack(features, 2)], 2))
        messages = torch.cat([local, weights @ local], 2)
        dirty = self.outlier(messages).squeeze(-1)
        pooled = torch.cat([local.amin(1), local.mean(1), local.amax(1)], 1)
        return p, d, z, sides, self.score(pooled).flatten(), dirty


def synthetic(n):
    """Make a random metric with clusters and additive vertex costs."""
    groups = torch.randint(2, 6, ()).item()
    xy = torch.rand(groups, 2)[torch.arange(n) % groups]
    xy = xy + torch.rand(()) * .2 * torch.randn(n, 2)
    c = torch.cdist(xy, xy, p=1)
    u = torch.rand(n) * .15
    c = c + u[:, None] + u
    c.fill_diagonal_(0)
    return c / c.max()


def objective(net, c):
    """Use the worst clean exchange and the spectral residual to score the output."""
    p, d, z, sides, score, dirty = net(c)
    n = len(c)
    pair = torch.triu_indices(n, n, 1)
    i, j = pair
    a, b = i[:, None], j[:, None]
    x, y = i[None, :], j[None, :]
    inner = c[a, b] + c[x, y]
    gap = torch.minimum(c[a, x] + c[b, y], c[a, y] + c[b, x]) - inner
    valid = (sides[:, a] & sides[:, b] & ~sides[:, x] & ~sides[:, y])
    margin = gap.masked_fill(~valid, torch.inf)
    worst = margin.amin((1, 2))
    rank_loss = (score - worst).square().mean()
    rank_loss += ((score.softmax(0) - (worst*12).softmax(0))**2).sum()
    conflicts = (margin <= 0).float()
    endpoints = torch.eye(n)[i] + torch.eye(n)[j]
    votes = (conflicts.sum(1) + conflicts.sum(2)) @ endpoints
    target = votes / votes.amax(1, keepdim=True).clamp_min(1)
    outlier_loss = nn.functional.binary_cross_entropy_with_logits(dirty, target)
    residual = (p[:, None] + p - c)/2 + d.diag() - z @ z.T
    ev = torch.linalg.eigvalsh(residual)
    fit_loss = ev[-1] + 3*torch.relu(-ev[0]) + residual.square().mean()
    s = -2*z @ z.T
    disjoint = (a != x) & (a != y) & (b != x) & (b != y)
    gain = inner - c[a, x] - c[b, y]
    nominal = s[a, b] + s[x, y] - s[a, x] - s[b, y]
    star_loss = torch.relu(gain - 2*nominal + .02)[disjoint & (gain > 0)].mean()
    return rank_loss + outlier_loss + fit_loss + star_loss


if __name__ == "__main__":
    torch.set_num_threads(1)
    torch.manual_seed(13579)
    model = Graph()
    optimizer = torch.optim.Adam(model.parameters(), lr=.004)
    probe = [synthetic(n) for n in (12, 16, 20)]
    for step in range(601):
        if step % 100 == 0:
            with torch.no_grad():
                print(step, [round(objective(model, c).item(), 5) for c in probe], flush=True)
        if step == 600:
            break
        optimizer.zero_grad()
        loss = objective(model, synthetic((12, 16, 20)[step % 3]))
        loss.backward()
        nn.utils.clip_grad_norm_(model.parameters(), 2., error_if_nonfinite=True)
        optimizer.step()
    torch.save(model.state_dict(), Path(".lake/graph.pt"))
