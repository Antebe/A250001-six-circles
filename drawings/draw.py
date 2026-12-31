"""draw.py: pictures of the drawings in this folder (standard library only).

  draw.py N INDEX > picture.svg               one arrangement of N circles (N = 3, 4, 5, 6) as an SVG picture, for instance: draw.py 6 208945 > 208945.svg
  draw.py N INDEX INDEX ... OUT.pdf           several arrangements on pages with 48 pictures
  draw.py N FIRST-LAST OUT.pdf                all arrangements from FIRST to LAST
  draw.py atlas                               writes atlas_3_4_5.pdf: all drawings with 3, 4 and 5 circles"""
import lzma, os, sys, zlib
HERE = os.path.dirname(os.path.abspath(__file__)); ALL = {3: 3, 4: 21, 5: 984, 6: 609423}
COLOUR = [(.80, .22, .15), (.13, .40, .72), (.10, .53, .30), (.62, .28, .66), (.80, .50, .05), (.25, .25, .25)]


def table(n, want=None):
    """{index: [(x, y, r), ...]} of the drawings with n circles"""
    f = f'{HERE}/drawings_{n}.txt'; T = {}
    with (open(f) if os.path.exists(f) else lzma.open(f + '.xz', 'rt')) as g:
        for l in g:
            i, *v = l.split(); i = int(i)
            if want is None or i in want: v = list(map(int, v)); T[i] = list(zip(v[0::3], v[1::3], v[2::3]))
    return T


def unit(C):
    """the drawing scaled into the unit square, y upwards"""
    w, h = max(x + r for x, y, r in C), max(y + r for x, y, r in C); s = max(w, h); dx, dy = (s - w) / 2, (s - h) / 2
    return [((x + dx) / s, (y + dy) / s, r / s) for x, y, r in C]


def svg(n, i, C):
    S = 480; out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="-10 -10 {S + 20} {S + 40}" width="{S + 20}" height="{S + 40}"><rect x="-10" y="-10" width="{S + 20}" height="{S + 40}" fill="white"/>']
    for (x, y, r), c in zip(unit(C), COLOUR): out.append(f'<circle cx="{x * S:.3f}" cy="{(1 - y) * S:.3f}" r="{r * S:.3f}" fill="none" stroke="rgb({",".join(str(round(255 * v)) for v in c)})" stroke-width="1.4"/>')
    return '\n'.join(out + [f'<text x="0" y="{S + 22}" font-family="Helvetica, Arial, sans-serif" font-size="14">arrangement {i} of {n} circles</text></svg>'])


def pdf(file, sections):
    """sections: [(title, [(index, circles or None)])]"""
    K = .5522847498; W, H, L, T, D = 595, 842, 40, 60, 86.5; pages = []
    def circle(x, y, r): return f'{x + r:.2f} {y:.2f} m ' + ' '.join(f'{x + a * r:.2f} {y + b * r:.2f} {x + c * r:.2f} {y + d * r:.2f} {x + e * r:.2f} {y + f * r:.2f} c' for a, b, c, d, e, f in ((1, K, K, 1, 0, 1), (-K, 1, -1, K, -1, 0), (-1, -K, -K, -1, 0, -1), (K, -1, 1, -K, 1, 0))) + ' S'
    for title, L48 in sections:
        for p in range(0, len(L48), 48):
            s = [f'BT /F 9 Tf {L} {H - 38} Td ({title}{f", page {p // 48 + 1} of {-(-len(L48) // 48)}" if len(L48) > 48 else ""}) Tj ET .45 w']
            for k, (i, C) in enumerate(L48[p:p + 48]):
                x0 = L + (k % 6) * D; y0 = H - T - 78 - (k // 6) * (D + 9); s.append(f'0 0 0 RG BT /F 7 Tf {x0:.2f} {y0 - 8:.2f} Td ({i}{"" if C else ": no drawing exists"}) Tj ET')
                for (x, y, r), c in zip(unit(C) if C else [], COLOUR): s.append('%.2f %.2f %.2f RG ' % c + circle(x0 + x * 76, y0 + y * 76, r * 76))
            pages.append(zlib.compress('\n'.join(s).encode('latin-1'), 9))
    O = ['<< /Type /Catalog /Pages 2 0 R >>', f'<< /Type /Pages /Count {len(pages)} /Kids [{" ".join(f"{4 + 2 * k} 0 R" for k in range(len(pages)))}] >>', '<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>']; B = [o.encode() for o in O]
    for k, z in enumerate(pages): B += [f'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {W} {H}] /Resources << /Font << /F 3 0 R >> >> /Contents {5 + 2 * k} 0 R >>'.encode(), f'<< /Length {len(z)} /Filter /FlateDecode >>\nstream\n'.encode() + z + b'\nendstream']
    d = b'%PDF-1.4\n'; at = []
    for k, b in enumerate(B): at.append(len(d)); d += f'{k + 1} 0 obj\n'.encode() + b + b'\nendobj\n'
    x = len(d); d += f'xref\n0 {len(B) + 1}\n0000000000 65535 f \n'.encode() + b''.join(f'{a:010d} 00000 n \n'.encode() for a in at) + f'trailer << /Size {len(B) + 1} /Root 1 0 R >>\nstartxref\n{x}\n%%EOF\n'.encode()
    open(file, 'wb').write(d); print(file, len(pages), 'pages')


def main():
    a = sys.argv[1:]
    if not a or a[0] in ('-h', '--help'): sys.exit(__doc__)
    if a[0] == 'atlas':
        A, B, E = table(3), table(4), table(5)
        pdf(HERE + '/atlas_3_4_5.pdf', [('The 3 connected arrangements of three circles and the 21 of four circles (on the sphere)', [(f'3 circles, {i}', A[i]) for i in range(3)] + [(f'4 circles, {i}', B[i]) for i in range(21)]),
                                        (f'Connected arrangements of five pseudocircles (on the sphere): {len(E)} of {ALL[5]} have a drawing', [(i, E.get(i)) for i in range(ALL[5])])]); return
    n = int(a[0]); out = a.pop() if a[-1].endswith('.pdf') else None; I = [i for w in a[1:] for i in (range(int(w.split('-')[0]), int(w.split('-')[1]) + 1) if '-' in w else [int(w)])]; T = table(n, set(I)); miss = [i for i in I if i not in T]
    if miss: print('no drawing with circles exists (see proofs/index.csv):', *miss[:20], file=sys.stderr)
    if out: pdf(out, [(f'Arrangements of {n} circles', [(i, T.get(i)) for i in I])])
    elif I[0] in T: print(svg(n, I[0], T[I[0]]))


if __name__ == '__main__': main()
