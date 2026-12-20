"""Regenerate the two vector figures in figures/ with ReportLab 4.4.4."""

from math import pi
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

OUT = Path(__file__).resolve().parent / 'figures'
OUT.mkdir(exist_ok=True)
FONT = Path(reportlab.__file__).parent / 'fonts'
for name, path in [('Vera', 'Vera.ttf'), ('Bold', 'VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(name, str(FONT/path)))

INK = HexColor('#152F42')
MUTED = HexColor('#445D6A')
GREEN = HexColor('#006960')
PALE = HexColor('#E0F1EE')
RUST = HexColor('#9F4622')
GREY = HexColor('#D4E0E4')
W = 448


def figure(file, height, title):
    c = Canvas(str(OUT / (file+'.pdf')), pagesize=(W, height), invariant=1, initialFontName="Vera")
    c.setAuthor('Brett Kuprel')
    c.setTitle(title)
    return c


def text(c, x, y, msg, size=9, color=INK, bold=False, align='center'):
    c.setFillColor(color)
    c.setFont('Bold' if bold else 'Vera', size)
    draw = dict(left=c.drawString, center=c.drawCentredString, right=c.drawRightString)
    draw[align](x, y, msg)


def line(c, x, y, u, v, color, width=1):
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(x, y, u, v)


def bounds(file='bounds', lower=.457):
    c = figure(file, 85, 'Coupling values on a common linear scale')

    def pos(a):
        return 13 + (a - 0.385) * (415 / 0.115)

    y = 41
    line(c, 11, y, pos(.5), y, GREY, 4)
    line(c, 11, y, pos(lower), y, GREEN, 4)
    path = c.beginPath()
    path.moveTo(3, y)
    path.lineTo(13, y+5)
    path.lineTo(13, y-5)
    path.close()
    c.setFillColor(GREEN)
    c.drawPath(path, fill=1, stroke=0)
    for value, number, label, color, up, adjust in [
        (pi/8, '0.3927', 'Prior bound', INK, True, 0),
        (pi/(pi+4), '0.4399', 'Linear charge', INK, False, -11),
        (lower, str(lower), 'Proved here', GREEN, True, -12),
        (.463, '0.463', 'Numerical estimate', RUST, False, 18),
        (.5, '0.500', 'Exact zero', INK, True, -13),
    ]:
        x = pos(value)
        sign = 1 if up else -1
        if value == .463:
            c.setDash(2, 1.5)
        line(c, x, y, x, y+sign*13, color, 1)
        c.setDash()
        c.setStrokeColor(color)
        c.setFillColor(color if value in (lower, .5) else HexColor('#FFFFFF'))
        c.circle(x, y, 3.6 if value in (lower, .5) else 2.9, fill=1, stroke=1)
        text(c, x+adjust, 58 if up else 17, number, 10, color, True)
        text(c, x+adjust, 71 if up else 5, label, 8.3, color)
    c.save()


def translates():
    c = figure('translates', 94, 'Three translates of a six-site witness on an open chain')
    x0, pitch = 44, 44.8
    for j in range(9):
        text(c, x0+(j+.5)*pitch, 83, str(j), 8.8, MUTED)
    text(c, 0, 83, 'Site', 8.8, MUTED, align='left')
    for r in range(3):
        y = 57-25*r
        text(c, 0, y+5.5, 'r = '+str(r), 9, INK, True, 'left')
        for j in range(9):
            x = x0 + pitch*j
            if r <= j < r+6:
                c.setFillColor(GREEN)
                c.rect(x, y, pitch-1.2, 18, fill=1, stroke=0)
            else:
                c.setFillColor(PALE if j < r else HexColor('#EFF3F5'))
                c.rect(x, y, pitch-1.2, 18, fill=1, stroke=0)
                label = 'Z' if j < r else 'I'
                text(c, x+pitch/2-.6, y+5.5, label, 9, GREEN if j < r else MUTED, True)
        center = x0 + (r+3)*pitch-.6
        c.setFillColor(GREEN)
        c.rect(center-48, y, 96, 18, stroke=0, fill=1)
        text(c, center, y+5.5, 'A   (six sites)', 9, HexColor('#FFFFFF'), True)
    line(c, x0+8*pitch-0.6, 3, x0+8*pitch-0.6, 79, INK, .8)
    c.save()


if __name__ == '__main__':
    bounds()
    translates()
