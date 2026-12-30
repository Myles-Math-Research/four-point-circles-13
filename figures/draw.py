# SPDX-License-Identifier: MIT
"""Draw the two label examples. Floating point is used only for the illustration."""
from math import cos, sin, tau, hypot
from pathlib import Path

points = [(cos(tau*i/13), 2*sin(tau*i/13)) for i in range(13)]

def through(i, j, k):
    """Intersection of two perpendicular bisectors in the plane."""
    (x, y), (u, v), (s, t) = (points[h] for h in (i,j,k))
    m = u*u + v*v - x*x - y*y
    n = s*s + t*t - x*x - y*y
    d = 2*((u-x)*(t-y) - (v-y)*(s-x))
    a = (m*(t-y) - n*(v-y))/d
    b = (n*(u-x) - m*(s-x))/d
    return a,b,hypot(a-x,b-y)

def draw():
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 516" width="860" height="516" role="img" aria-labelledby="title desc">',
        '<title id="title">Counting distinct points in the ellipse example</title>',
        '<desc id="desc">The first circle meets labels 0, 2, 5 and 6. The second meets only 0, 1 and 6 and is tangent at 6.</desc>',
        '<rect width="860" height="516" rx="18" fill="#f7f9fc"/>',
        '<path d="M430 30V486" stroke="#cfd9e4"/>',
        '<g font-family="DejaVu Sans, sans-serif" text-anchor="middle">',
    ]
    add = lines.append
    scale, cy = 84, 231
    for cx,ids,color,fill in [(215,(0,2,5,6),'#006957','#d9f3eb'),
                              (645,(0,1,6,6),'#ab421c','#feecde')]:
        a,b,r = through(*ids[:3])
        hits = [i for i,(x,y) in enumerate(points) if abs(hypot(x-a,y-b)-r)<1e-10]
        if hits != sorted(set(ids)) or sum(ids)!=13:
            raise ValueError(hits)
        add(f'<circle cx="{cx+scale*a:.3f}" cy="{cy-scale*b:.3f}" r="{scale*r:.3f}" stroke="{color}" stroke-width="3.2" fill="{fill}"/>')
        add(f'<ellipse cx="{cx}" cy="{cy}" rx="{scale}" ry="{2*scale}" stroke="#62748b" stroke-dasharray="5 5" stroke-width="1.6" fill="none"/>')
        for i,(x,y) in enumerate(points):
            X,Y = cx+scale*x,cy-scale*y
            h = hypot(x,y/4)
            tx,ty=X+25*x/h,Y-25*y/4/h+6
            if i == 1 and ids[1] == 2:
                tx += 17
            active = i in hits
            ink = color if active else '#425670'
            if ids.count(i)==2:
                add(f'<circle cx="{X:.3f}" cy="{Y:.3f}" r="12" fill="none" stroke="{ink}" stroke-width="1.8"/>')
            add(f'<circle cx="{X:.3f}" cy="{Y:.3f}" r="{8 if active else 5.3}" stroke="white" stroke-width="2" fill="{ink}"/>')
            add(f'<text x="{tx:.3f}" y="{ty:.3f}" font-size="18" font-weight="{700 if active else 400}" fill="{ink}">{i}</text>')
        formula = " + ".join(map(str,ids))+" = 13"
        add(f'<text x="{cx}" y="477" font-size="24" font-weight="bold" fill="{color}">{formula}</text>')
    return "\n".join(lines + ['</g>','</svg>',''])

if __name__ == "__main__":
    Path(__file__).with_name("ellipse.svg").write_bytes(draw().encode("utf-8"))
