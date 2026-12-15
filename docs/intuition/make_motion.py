"""Two permutations on twelve slots.

Install Pillow and run python make_motion.py to rebuild motion.gif beside this file.
"""

from math import factorial, pi, sin
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, TEXT, MUTED, GRID = "#0B192B", "#FFF4DD", "#A9BDCF", "#274157"
TEAL, AMBER, CORAL = "#49DBCF", "#FFC85A", "#FF8776"


@lru_cache(None)
def face(size, style):
    choices = {
        "regular": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    for name in choices[style]:
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    raise OSError("Please install Segoe UI and Consolas, or DejaVu Sans and Mono.")


def label(d, x, y, text, size, color=TEXT, style="regular", anchor="mm"):
    d.text((round(x*S), round(y*S)), text, font=face(size, style),
           fill=color, anchor=anchor)


def line(d, points, color, width=1):
    d.line([(round(x*S), round(y*S)) for x, y in points],
           fill=color, width=round(width*S), joint="curve")


def dot(d, x, y, r, color):
    d.ellipse(tuple(round(p*S) for p in (x-r, y-r, x+r, y+r)), fill=color)


def box(d, x1, y1, x2, y2, r, fill, border=None, width=1):
    d.rounded_rectangle(tuple(round(p*S) for p in (x1, y1, x2, y2)),
                        round(r*S), fill=fill, outline=border, width=round(width*S))


PAIRED = tuple(2*b + j for b in (0, 2, 1, 3, 5, 4) for j in (0, 1))
SPLIT = list(PAIRED)
SPLIT[3], SPLIT[4] = SPLIT[4], SPLIT[3]
KEPT = factorial(6) * 2**6
LOST = factorial(12) - KEPT


def broken_pairs(p):
    assert sorted(p) == list(range(12))
    return {i for i in range(6) if p[2*i]//2 != p[2*i+1]//2}


assert not broken_pairs(PAIRED)
assert broken_pairs(SPLIT) == {1, 2}
assert KEPT == 46080 and LOST == 478955520


def slot(i):
    return 102 + 40*(i//2) + 13*(i % 2)


def point(x, i, j, t):
    curve = t*t*(3 - 2*t)
    return x + 250*t, slot(i) + (slot(j)-slot(i))*curve


def routes(d, x, perm, phase):
    for col in (x, x + 250):
        label(d, col, 66, "ROWS" if col == x else "COLUMNS", 14, MUTED, "bold")
        for a in range(6):
            y = slot(2*a)
            box(d, col-13, y-10, col+13, y+23, 10, "#152F46", "#52728A")
            dx = -29 if col == x else 29
            label(d, col+dx, y+5, str(a+1), 16, MUTED, "mono")

    for i, j in enumerate(perm):
        color = {1: TEAL, 2: CORAL}.get(i//2, "#7D9EB7")
        wire = [point(x, i, j, k/60) for k in range(61)]
        line(d, wire, NAVY, 6)
        line(d, wire, color, 2)
        for a, b in (wire[0], wire[-1]):
            dot(d, a, b, 4.5, color)
    # Particles fade to zero radius as the next pass begins.
    for i, j in enumerate(perm):
        t = (phase - (i//2)*0.035) % 1
        color = {1: TEAL, 2: CORAL}.get(i//2, TEXT)
        a, b = point(x, i, j, t)
        radius = min(1, 7*sin(pi*t)) * 5
        dot(d, a, b, radius*1.35, NAVY)
        dot(d, a, b, radius, color)


def draw_frame(d, phase):
    line(d, [(420, 24), (420, 396)], GRID, 1.5)
    for x, name, perm, count, note in (
        (210, "Pairs stay together", PAIRED, KEPT, "Kept by the block permanent"),
        (630, "Two pairs split", SPLIT, LOST, "All matchings with any split"),
    ):
        label(d, x, 30, name, 25, TEXT, "bold")
        routes(d, x-125, perm, (phase + 1/3) % 1)
        label(d, x, 353, f"{count:,}", 30, AMBER, "mono")
        label(d, x, 384, note, 18, MUTED)


def render(count=72):
    frames = []
    for i in range(count):
        img = Image.new("RGB", (W*S, H*S), NAVY)
        draw_frame(ImageDraw.Draw(img), i / count)
        frames.append(img.resize((W, H), Image.Resampling.LANCZOS))
    # A single palette keeps stationary lines and text stable between frames.
    sample = Image.new("RGB", (W, H*6))
    for j in range(6):
        sample.paste(frames[j*count//6], (0, j*H))
    palette = sample.quantize(colors=128)
    frames = [im.quantize(palette=palette, dither=Image.Dither.NONE) for im in frames]
    path = Path(__file__).with_name("motion.gif")
    frames[0].save(path, save_all=True, append_images=frames[1:],
                   duration=70, loop=0, disposal=1, optimize=True)


if __name__ == "__main__":
    render()
