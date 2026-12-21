"""Vector figures for the spin-block proof. Run from paper/ with ReportLab."""

from figures import bounds, figure, text, line, INK, MUTED, PALE, GREEN, GREY, RUST
from reportlab.lib.colors import white


def draw():
    c = figure("spin-block", 86, "Moving the shifted bracket by a boundary difference")
    x = 90
    dx = 39
    for k in range(9):
        text(
            c,
            x + k * dx + dx / 2,
            77,
            str(k) if k < 4 else ["...", "m-2", "m-1", "m", "m+1"][k - 4],
            8,
            MUTED,
        )
    for y, label, start in [(52, "Before", 1), (9, "After", 0)]:
        text(c, 1, y + 5, label, 9.3, INK, True, "left")
        for i in range(9):
            c.setFillColor(PALE if i in range(start, start + 8) else GREY)
            c.rect(x + dx * i + 1, y, dx - 2, 17, fill=1, stroke=0)
        p = x + dx * start + 1
        c.setFillColor(GREEN)
        c.rect(p, y, 8 * dx - 2, 17, fill=1, stroke=0)
        text(c, p + 4 * dx - 1, y + 5, "K   on   m+1   sites", 9.2, white, True)
        text(c, x + (8.5 if not start else 0.5) * dx, y + 5, "I", 9, INK, True)
    for k in (1, 9):
        a = x + dx * k - 2
        line(c, a, 48, a - dx + 6, 31, RUST, 1)
        line(c, a - dx + 6, 31, a - dx + 12, 31, RUST, 1)
        line(c, a - dx + 6, 31, a - dx + 9, 37, RUST, 1)
    text(c, x + dx * 4.5, 36, "Add the boundary difference", 8.9, RUST, True)
    c.save()


if __name__ == "__main__":
    draw()
    bounds("spin-bounds", 0.4601, 0.49925)
