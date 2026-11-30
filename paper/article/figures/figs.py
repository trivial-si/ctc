"""figs.py: the five drawings of the 15-vertex paper, as SVG (fig1.svg .. fig5.svg) and PDF
(via rsvg-convert).

Figure 1 is drawn from c6_drawing.json, a verified thrackle drawing of the 6-cycle.
Figures 2 and 3 are schematic (cut along an edge; the three minimal shapes).
Figure 4 shows the discharging rules of Proposition count15 (7/13 to hexagons, 2/13 to octagons).
Figure 5 is the exact subdivided honeycomb of bound15-scripts/pattern_check.py: 6 octagons,
10 decagons and 2 twelve-gons per period (68 vertices, 86 edges, m/n = 43/34), satisfying (H15).
"""
import json, math, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
INK, SOFT, RULE = "#16191f", "#6a7380", "#b9c0ca"
BLUE, FILL, RED = "#1d5a9e", "#dfe9f6", "#b4452c"
WARM = "#f7e7e2"
FONT = "font-family=\"'Latin Modern Roman', 'Liberation Serif', serif\""


def svg(w, h, body):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
            f'{FONT} font-size="13">\n{body}\n</svg>\n')


def text(x, y, s, anchor="middle", size=13, fill=INK, style=""):
    return f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}" font-size="{size}" fill="{fill}" {style}>{s}</text>'


def it(s): return f'<tspan font-style="italic">{s}</tspan>'
def sub(s): return f'<tspan baseline-shift="sub" font-size="70%">{s}</tspan>'


# ---------------------------------------------------------------- Figure 1: a thrackle and a triangle
def beziers(d):
    nums = list(map(float, re.findall(r"-?\d+\.?\d*", d)))
    pts = [(nums[i], nums[i + 1]) for i in range(0, len(nums), 2)]
    return [(pts[i], pts[i + 1], pts[i + 2], pts[i + 3]) for i in range(0, len(pts) - 1, 3)]


def bez(c, t):
    (x0, y0), (x1, y1), (x2, y2), (x3, y3) = c
    u = 1 - t
    return (u ** 3 * x0 + 3 * u * u * t * x1 + 3 * u * t * t * x2 + t ** 3 * x3,
            u ** 3 * y0 + 3 * u * u * t * y1 + 3 * u * t * t * y2 + t ** 3 * y3)


def fig1(tri_edges=(1, 4, 5)):
    D = json.load(open(os.path.join(HERE, "c6_drawing.json")))
    t = next(t for t in D["tris"] if tuple(t["edges"]) == tuple(tri_edges))
    poly = [bez(c, i / 24) for c in beziers(t["fill"]) for i in range(24)]
    def inside(p):
        x, y = p; c = False
        for i in range(len(poly)):
            (x1, y1), (x2, y2) = poly[i], poly[(i + 1) % len(poly)]
            if (y1 > y) != (y2 > y) and x < x1 + (y - y1) * (x2 - x1) / (y2 - y1): c = not c
        return c
    votes = {0: 0, 1: 0}
    for i, sg in enumerate(D["segs"]):
        if t["ss"][i] >= 0:
            cs = beziers(sg["d"])
            votes[t["ss"][i]] += 1 if inside(bez(cs[len(cs) // 2], 0.5)) else -1
    inner = 1 if votes[1] > votes[0] else 0
    out = [f'<path d="{t["fill"]}" fill="{FILL}" stroke="none"/>']
    for i, sg in enumerate(D["segs"]):
        if t["ss"][i] >= 0 and t["ss"][i] != inner:
            out.append(f'<path d="{sg["d"]}" fill="none" stroke="{SOFT}" stroke-width="1.6"/>')
    for i, sg in enumerate(D["segs"]):
        if t["ss"][i] == inner:
            out.append(f'<path d="{sg["d"]}" fill="none" stroke="{BLUE}" stroke-width="3.2" stroke-linecap="round"/>')
    for i, sg in enumerate(D["segs"]):
        if t["ss"][i] < 0:
            out.append(f'<path d="{sg["d"]}" fill="none" stroke="{INK}" stroke-width="2.6" stroke-linecap="round"/>')
    cx0 = sum(nd["x"] for nd in D["nodes"] if nd["v"] >= 0) / 6
    cy0 = sum(nd["y"] for nd in D["nodes"] if nd["v"] >= 0) / 6
    for k, nd in enumerate(D["nodes"]):
        if nd["v"] >= 0:
            out.append(f'<circle cx="{nd["x"]}" cy="{nd["y"]}" r="4.6" fill="{INK}"/>')
            if k not in t["c"]:
                dx, dy = nd["x"] - cx0, nd["y"] - cy0; r = math.hypot(dx, dy) or 1
                out.append(text(nd["x"] + 14 * dx / r, nd["y"] + 14 * dy / r + 5, it("v") + sub(str(nd["v"] + 1)), size=17, fill=INK))
        elif k in t["c"]:
            out.append(f'<circle cx="{nd["x"]}" cy="{nd["y"]}" r="3.6" fill="#fff" stroke="{INK}" stroke-width="1.6"/>')
        else:
            out.append(f'<circle cx="{nd["x"]}" cy="{nd["y"]}" r="2.3" fill="{SOFT}"/>')
    if tuple(tri_edges) == (1, 4, 5):
        tx = sum(D["nodes"][k]["x"] for k in t["c"]) / 3; ty = sum(D["nodes"][k]["y"] for k in t["c"]) / 3
        def mid(indices):
            cs = [c for i in indices for c in beziers(D["segs"][i]["d"])]
            return bez(cs[len(cs) // 2], 0.0) if len(cs) % 2 == 0 else bez(cs[len(cs) // 2], 0.5)
        def label(indices, name, dist, col=INK, inward=False):
            mx, my = mid(indices)
            dx, dy = mx - tx, my - ty; r = math.hypot(dx, dy) or 1
            sgnv = -1 if inward else 1
            out.append(text(mx + sgnv * dist * dx / r, my + sgnv * dist * dy / r + 5, name, size=17, fill=col))
        side = {e: [i for i, sg in enumerate(D["segs"]) if sg["e"] == e and t["ss"][i] < 0] for e in tri_edges}
        label(side[5], it("e") + sub("1"), 17)
        label(side[4], it("e") + sub("2"), 17)
        mx, my = mid(side[1]); out.append(text(mx + 36, my - 6, it("r"), size=17))
        ins = [i for i, sg in enumerate(D["segs"]) if t["ss"][i] == inner]
        mx, my = mid(ins); out.append(text(mx + 13, my + 6, it("e"), size=17, fill=BLUE))
        u = next(D["nodes"][k] for k in t["c"] if D["nodes"][k]["v"] >= 0)
        dx, dy = u["x"] - tx, u["y"] - ty; r = math.hypot(dx, dy) or 1
        out.append(text(u["x"] + 15 * dx / r, u["y"] + 15 * dy / r + 5, it("u"), size=17))
    return D, t, out


# ---------------------------------------------------------------- Figure 2: cutting along an edge
def fig2():
    xl, xr, cy, hg = 70, 330, 150, 18
    P1, Q2, Q1 = (128, cy - hg), (262, cy - hg), (214, cy + hg)
    P1b, Q2b, Q1b = (128, cy + hg), (262, cy + hg), (214, cy - hg)
    ang = math.radians(55)
    P2 = (xr + hg * math.cos(ang), cy - hg * math.sin(ang))
    z, w = (140, 52), (236, 236)
    def path(d, col, wd=2.4, extra=""):
        return f'<path d="{d}" fill="none" stroke="{col}" stroke-width="{wd}" stroke-linecap="round" {extra}/>'
    def cubic(c):
        (x0, y0), (x1, y1), (x2, y2), (x3, y3) = c
        return f"M{x0:.1f},{y0:.1f} C{x1:.1f},{y1:.1f} {x2:.1f},{y2:.1f} {x3:.1f},{y3:.1f}"
    def head(c, t, col, forward=True):
        x, y = bez(c, t)
        xa, ya = bez(c, t - 0.01); xb, yb = bez(c, t + 0.01)
        ux, uy = xb - xa, yb - ya
        if not forward: ux, uy = -ux, -uy
        L = math.hypot(ux, uy); ux, uy = ux / L, uy / L; hx, hy = -uy, ux
        return (f'<path d="M{x + 6 * ux:.1f},{y + 6 * uy:.1f} L{x - 5 * ux + 4.4 * hx:.1f},{y - 5 * uy + 4.4 * hy:.1f} '
                f'L{x - 5 * ux - 4.4 * hx:.1f},{y - 5 * uy - 4.4 * hy:.1f} Z" fill="{col}"/>')
    hole = (f"M{xl},{cy - hg} L{xr},{cy - hg} A{hg},{hg} 0 0 1 {xr},{cy + hg} "
            f"L{xl},{cy + hg} A{hg},{hg} 0 0 1 {xl},{cy - hg} Z")
    o = [f'<path d="{hole}" fill="#e7eaef" stroke="{INK}" stroke-width="2.2" stroke-linejoin="round"/>']
    o.append(f'<path d="M{P1[0]},{P1[1]} L{xr},{cy - hg} A{hg},{hg} 0 0 1 {P2[0]:.1f},{P2[1]:.1f}" fill="none" '
             f'stroke="{BLUE}" stroke-width="5.5" stroke-opacity="0.35" stroke-linecap="round"/>')
    o.append(f'<line x1="{xl}" y1="{cy}" x2="{xr}" y2="{cy}" stroke="{INK}" stroke-width="1.3"/>')
    o.append(f'<path d="M292,{cy} L283,{cy - 3.6} L283,{cy + 3.6} Z" fill="{INK}"/>')
    for (px, py), (qx, qy) in ((P1b, (124, 197)), (Q2b, (266, 197)), (Q1b, (210, 103)), (P2, (xr, cy))):
        o.append(path(f"M{px:.1f},{py:.1f} L{qx},{qy}", SOFT, 1.6, 'stroke-dasharray="2 4"'))
    e1 = (z, (132, 82), (128, 106), P1)
    e2 = (z, (225, 45), (310, 85), P2)
    f1 = (w, (230, 214), (220, 192), Q1)
    f2a = (w, (295, 252), (378, 236), (386, 168))
    f2b = ((386, 168), (391, 124), (356, 80), (320, 76))
    f2c = ((320, 76), (298, 74), (274, 104), Q2)
    for c in (e1, e2): o.append(path(cubic(c), BLUE))
    for c in (f1, f2a, f2b, f2c): o.append(path(cubic(c), RED))
    o += [head(e1, 0.5, BLUE, forward=False), head(e2, 0.5, BLUE),
          head(f1, 0.5, RED, forward=False), head(f2b, 0.45, RED)]
    for (px, py), col in ((z, BLUE), (w, RED)):
        o.append(f'<circle cx="{px}" cy="{py}" r="4.6" fill="{col}"/>')
    for px, py in (P1, Q2, Q1, P2):
        o.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="3.2" fill="#fff" stroke="{INK}" stroke-width="1.5"/>')
    for px in (xl, xr):
        o.append(f'<circle cx="{px}" cy="{cy}" r="4.2" fill="{INK}"/>')
    o += [text(xl - hg - 11, cy + 5, it("x"), size=15), text(xr + hg + 10, cy + 6, it("y"), size=15),
          text(300, cy - 5, it("r"), size=13),
          text(184, cy - 5.5, "left side of " + it("r"), size=10.5, fill=SOFT),
          text(184, cy + 13, "right side of " + it("r"), size=10.5, fill=SOFT),
          text(z[0] - 13, z[1] + 2, it("z"), size=15, fill=BLUE), text(w[0] - 13, w[1] + 12, it("w"), size=15, fill=RED),
          text(P1[0] - 15, P1[1] - 6, it("P") + sub("1"), size=14, fill=BLUE),
          text(P2[0] + 15, P2[1] - 7, it("P") + sub("2"), size=14, fill=BLUE),
          text(Q1[0] - 15, Q1[1] + 17, it("Q") + sub("1"), size=14, fill=RED),
          text(Q2[0] - 16, Q2[1] - 7, it("Q") + sub("2"), size=14, fill=RED),
          text(226, 38, it("A"), size=16, fill=BLUE), text(402, 190, it("B"), size=16, fill=RED),
          text(120, 92, it("e") + sub("1"), size=13, fill=BLUE), text(272, 62, it("e") + sub("2"), size=13, fill=BLUE),
          text(238, 198, it("f") + sub("1"), size=13, fill=RED), text(356, 240, it("f") + sub("2"), size=13, fill=RED)]
    def arrow(x1, y1, x2, y2):
        ux, uy = x2 - x1, y2 - y1; L = math.hypot(ux, uy); ux, uy = ux / L, uy / L
        hx, hy = -uy, ux
        return (f'<line x1="{x1}" y1="{y1}" x2="{x2 - 5 * ux:.1f}" y2="{y2 - 5 * uy:.1f}" stroke="{INK}" stroke-width="1.6"/>'
                f'<path d="M{x2},{y2} L{x2 - 8 * ux + 3.6 * hx:.1f},{y2 - 8 * uy + 3.6 * hy:.1f} L{x2 - 8 * ux - 3.6 * hx:.1f},{y2 - 8 * uy - 3.6 * hy:.1f} Z" fill="{INK}"/>')
    o += [arrow(72, 262, 72, 216), arrow(46, 242, 100, 242),
          text(79, 224, it("f"), size=13, anchor="start"), text(92, 237, it("e"), size=13),
          text(108, 260, "sgn(" + it("e") + ", " + it("f") + ") = +1", size=12, anchor="start", fill=SOFT)]
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="30 24 384 244" width="384" height="244" {FONT} font-size="13">\n'
            + "\n".join(o) + "\n</svg>\n")


# ---------------------------------------------------------------- Figure 3: the three shapes
def polygon(cx, cy, r, k, phase=0.0):
    return [(cx + r * math.cos(phase + 2 * math.pi * i / k), cy + r * math.sin(phase + 2 * math.pi * i / k)) for i in range(k)]


def fig3():
    W, H = 470, 118
    o, dots, big = [], [], []
    def poly(pts, close=True):
        d = "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts) + (" Z" if close else "")
        o.append(f'<path d="{d}" fill="none" stroke="{INK}" stroke-width="1.8" stroke-linejoin="round"/>')
        dots.extend(pts)
    a = polygon(44, 48, 30, 6); b = polygon(104, 48, 30, 6, math.pi)
    poly(a); poly(b); big.append((74, 48))
    c = polygon(196, 48, 30, 6); d = polygon(296, 48, 27, 5, math.pi)
    poly(c); poly(d); poly([(226, 48), (247.5, 48), (269, 48)], False); big += [(226, 48), (269, 48)]
    p, q = (356, 48), (444, 48)
    poly([p, (382, 18), (418, 18), q], False); poly([p, (400, 48), q], False); poly([p, (382, 78), (418, 78), q], False)
    big += [p, q]
    for x, y in dots: o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.7" fill="{INK}"/>')
    for x, y in big: o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.3" fill="{INK}"/>')
    o += [text(74, 108, "figure-eight", size=13, fill=SOFT), text(247, 108, "dumbbell", size=13, fill=SOFT),
          text(400, 108, "theta graph", size=13, fill=SOFT)]
    return svg(W, H, "\n".join(o))


# ---------------------------------------------------------------- Figure 4: discharging rules for (H16)
def fig4():
    """Three panels: hexagon (+2/3 x 6 = 10), octagon (+1/4 x 8 = 10), decagon (10, neutral)."""
    W, H = 560, 184
    o = []

    def draw_arrow(sx, sy, ex, ey, col):
        ux, uy = ex - sx, ey - sy
        L = math.hypot(ux, uy)
        ux, uy = ux / L, uy / L
        hx, hy = -uy, ux
        o.append(f'<line x1="{sx:.1f}" y1="{sy:.1f}" x2="{ex - 4.8 * ux:.1f}" y2="{ey - 4.8 * uy:.1f}" '
                 f'stroke="{col}" stroke-width="1.5"/>')
        o.append(f'<path d="M{ex:.1f},{ey:.1f} L{ex - 6.2 * ux + 3.2 * hx:.1f},{ey - 6.2 * uy + 3.2 * hy:.1f} '
                 f'L{ex - 6.2 * ux - 3.2 * hx:.1f},{ey - 6.2 * uy - 3.2 * hy:.1f} Z" fill="{col}"/>')

    def face(cx, cy, r, k, lab, neighbours, fill_col, arrow_dir="in", arrow_col=BLUE):
        # Put a flat side at the top (so labels sit nicely)
        phase = -math.pi / 2 - math.pi / k
        pts = polygon(cx, cy, r, k, phase)
        o.append('<path d="M' + " L".join(f"{px:.1f},{py:.1f}" for px, py in pts)
                 + f' Z" fill="{fill_col}" stroke="{INK}" stroke-width="1.8" stroke-linejoin="round"/>')
        o.append(text(cx, cy + 5.5, lab, size=16))
        for i in range(k):
            (ax, ay), (bx, by) = pts[i], pts[(i + 1) % k]
            mx, my = (ax + bx) / 2, (ay + by) / 2
            ux, uy = mx - cx, my - cy
            L = math.hypot(ux, uy); ux, uy = ux / L, uy / L
            name, active = neighbours[i]
            ldist = 36 if k <= 8 else 26
            o.append(text(mx + ldist * ux, my + ldist * uy + 4.2, name,
                          size=(11.5 if k <= 8 else 10.5), fill=(INK if active else SOFT)))
            if active:
                if arrow_dir == "in":
                    draw_arrow(mx + 22 * ux, my + 22 * uy, mx + 4.5 * ux, my + 4.5 * uy, arrow_col)
                else:
                    draw_arrow(mx + 4.5 * ux, my + 4.5 * uy, mx + 22 * ux, my + 22 * uy, arrow_col)

    face(90, 82, 28, 6, "6", [("≥14", True)] * 6, FILL, "in", BLUE)
    face(278, 82, 31, 8, "8", [("≥12", True)] * 8, FILL, "in", BLUE)
    face(468, 82, 33, 10, "10", [("≥10", False)] * 10, "#f4f6f9", "in", BLUE)

    # Transfer weight annotations tucked cleanly in open space beside an arrow
    o.append(text(112, 42, "2/3", size=11.5, fill=BLUE))
    o.append(text(300, 38, "1/4", size=11.5, fill=BLUE))

    # Balance formulas below each panel
    o.append(text(90, 173, "6 + 6 · 2/3 = 10", size=12.5))
    o.append(text(278, 173, "8 + 8 · 1/4 = 10", size=12.5))
    o.append(text(468, 173, "10 + 0 = 10", size=12.5))
    return svg(W, H, "\n".join(o))


# ---------------------------------------------------------------- Figure 5: all-decagon honeycomb (m/n = 5/4)
def fig5():
    """Stretched hexagonal lattice for (H16) sharpness: vertical edges have length 1,
    both diagonal edge directions are subdivided once into paths of length 2 (open dots).
    Every face is a decagon (10); a fundamental period (dashed parallelogram) contains
    1 decagon, 4 vertices (2 of degree 3, 2 of degree 2), and 5 edges (m/n = 5/4), and
    every connected subgraph with two cycles has at least 17 vertices."""
    R = 30.0
    rt3 = math.sqrt(3.0)
    e1 = (rt3 * R, 0.0)
    e2 = (0.5 * rt3 * R, -1.5 * R)

    def center(i, j):
        return (i * e1[0] + j * e2[0], i * e1[1] + j * e2[1])

    # Pointy-top hexagon vertices around (cx, cy): angles -90, -30, 30, 90, 150, 210 deg
    # (in SVG y-down coordinates, edges 1->2 and 4->5 are vertical length-1 edges)
    angles = [math.radians(a) for a in (-90, -30, 30, 90, 150, 210)]

    def hex_pts(cx, cy):
        return [(cx + R * math.cos(a), cy + R * math.sin(a)) for a in angles]

    def snap(p):
        return (round(p[0], 1), round(p[1], 1))

    o = []
    face_labels = []
    deg3_pts = {}
    edges = {}  # (p1, p2) -> is_vertical

    for i in range(-3, 6):
        for j in range(-2, 5):
            cx, cy = center(i, j)
            pts = hex_pts(cx, cy)
            d = "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts) + " Z"
            o.append(f'<path d="{d}" fill="#f7f9fc" stroke="none"/>')
            face_labels.append((cx, cy))
            for k in range(6):
                p1, p2 = pts[k], pts[(k + 1) % 6]
                k1, k2 = snap(p1), snap(p2)
                deg3_pts[k1] = p1
                deg3_pts[k2] = p2
                ekey = (k1, k2) if k1 < k2 else (k2, k1)
                is_vert = abs(p1[0] - p2[0]) < 1e-3
                edges[ekey] = (p1, p2, is_vert)

    sub_pts = []
    for p1, p2, is_vert in edges.values():
        x1, y1 = p1
        x2, y2 = p2
        sw = "1.75" if is_vert else "1.35"
        o.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
                 f'stroke="{INK}" stroke-width="{sw}"/>')
        if not is_vert:
            sub_pts.append(((x1 + x2) / 2.0, (y1 + y2) / 2.0))

    for x, y in deg3_pts.values():
        o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.7" fill="{INK}"/>')
    for x, y in sub_pts:
        o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.3" fill="#ffffff" stroke="{INK}" stroke-width="1.2"/>')

    # Viewport covering a clean ~3.8 x 3.2 honeycomb patch
    # Fundamental period parallelogram shifted cleanly off vertices:
    # encloses 2 solid dots (degree 3) + 2 open dots (degree 2) = 4 vertices, 5 edges, 1 decagon
    ox, oy = center(0, 0)
    ox += 0.08 * R
    oy += 0.25 * R
    cell = [
        (ox, oy),
        (ox + e1[0], oy + e1[1]),
        (ox + e1[0] + e2[0], oy + e1[1] + e2[1]),
        (ox + e2[0], oy + e2[1]),
    ]

    cx_mid, cy_mid = center(0.65, 0.55)
    vw, vh = 248.0, 186.0
    vx, vy = cx_mid - vw / 2.0, cy_mid - vh / 2.0

    for cx, cy in face_labels:
        if vx + 12 < cx < vx + vw - 12 and vy + 12 < cy < vy + vh - 12:
            o.append(text(cx, cy + 4.2, "10", size=12.0, fill=SOFT))

    cd = "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in cell) + " Z"
    o.append(f'<path d="{cd}" fill="none" stroke="{RED}" stroke-width="1.65" stroke-dasharray="5 3.5"/>')

    body = f'<defs><clipPath id="cp5"><rect x="{vx:.1f}" y="{vy:.1f}" width="{vw:.1f}" height="{vh:.1f}"/></clipPath></defs>\n'
    body += '<g clip-path="url(#cp5)">\n' + "\n".join(o) + '\n</g>'
    body += f'\n<rect x="{vx + 0.5:.1f}" y="{vy + 0.5:.1f}" width="{vw - 1:.1f}" height="{vh - 1:.1f}" fill="none" stroke="{RULE}" stroke-width="0.8"/>'
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{vx:.1f} {vy:.1f} {vw:.1f} {vh:.1f}" '
            f'width="{vw:.0f}" height="{vh:.0f}" {FONT} font-size="13">\n{body}\n</svg>\n')


def write_all(outdir=None, only=None):
    outdir = outdir or HERE
    os.makedirs(outdir, exist_ok=True)
    items = []
    if only is None or 1 in only:
        D, t, body = fig1((1, 4, 5))
        crop = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="24 24 430 432" width="430" height="432" {FONT} font-size="13">\n'
                + "\n".join(body) + "\n</svg>\n")
        items.append(("fig1", crop))
    if only is None or 2 in only:
        items.append(("fig2", fig2()))
    if only is None or 3 in only:
        items.append(("fig3", fig3()))
    if only is None or 4 in only:
        items.append(("fig4", fig4()))
    if only is None or 5 in only:
        items.append(("fig5", fig5()))
    for name, content in items:
        svg_path = os.path.join(outdir, f"{name}.svg")
        pdf_path = os.path.join(outdir, f"{name}.pdf")
        with open(svg_path, "w") as f:
            f.write(content)
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", pdf_path, svg_path], check=True)
        print(f"wrote {svg_path} and {pdf_path}")


if __name__ == "__main__":
    only = {int(a) for a in sys.argv[1:]} if len(sys.argv) > 1 else None
    write_all(HERE, only)
