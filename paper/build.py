"""Typeset the Chinese papers, preserving the XeLaTeX outlines and links."""
from argparse import ArgumentParser
from io import BytesIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
OUTPUT = HERE.parent / "output" / "pdf"
PAPERS = {
    "polynomial-zh": ("subquadratic-zh", "有向围长猜想的一个次二次充分条件", "Exact bound | Order exponent 65/33"),
    "reverse-zh": ("reverse-count-zh", "用反向计数扩大有向围长猜想的精确范围", "Exact bound | Reverse count"),
    "finite-zh": ("finite-bounds-zh", "有向围长的两个有限范围定理及其 Lean 证明", "Verified bounds"),
    "long-girth-zh": ("directed-girth-zh", "渐近界的候选证明。完整猜想尚未解决。", "Research draft"),
}


def headings(width, height, total, title):
    stream = BytesIO()
    c = Canvas(stream, pagesize=(width, height), invariant=True, pageCompression=1)
    sea, slate, light = map(HexColor, ("#006B65", "#4e6570", "#bccfd1"))
    left = 25 * 72 / 25.4
    right = width - left
    for idx in range(1, total + 1):
        c.setStrokeColor(light)
        c.setLineWidth(0.5)
        c.line(left, 52, right, 52)
        c.setFillColor(slate)
        c.setFont("Helvetica", 8.1)
        c.drawString(left, 36, f"{title}     /     2026-12-30")
        c.setFont("Helvetica-Bold", 8.1)
        c.setFillColor(sea)
        c.drawRightString(right, 36, f"{idx:02d}   /   {total:02d}")
        if idx != 1:
            c.line(left, height - 53, right, height - 53)
            c.setFillColor(sea)
            c.setFont("Helvetica-Bold", 8.5)
            c.drawString(left, height - 43, "DIRECTED GIRTH")
            c.setFillColor(slate)
            c.setFont("Helvetica", 8.5)
            c.drawRightString(right, height - 43, "Caccetta–Häggkvist")
        c.showPage()
    c.save()
    stream.seek(0)
    return PdfReader(stream)


def build(source, work):
    output, subject, status = PAPERS[source]
    target = OUTPUT / f"{output}.pdf"
    command = [
        "xelatex", "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape",
        f"-output-directory={work}", f"-jobname={source}",
        r"\def\OverlayEdition{1}\input{" + source + ".tex}",
    ]
    for _ in range(2):
        job = subprocess.run(command, cwd=HERE, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        if job.returncode:
            raise RuntimeError(job.stdout.decode("utf-8", errors="replace")[-1500:])
    log = (work / f"{source}.log").read_text(encoding="utf-8", errors="replace")
    for line in log.splitlines():
        if any(x in line for x in ("Overfull", "Missing character", "undefined", "Warning:")):
            print(line)
    body = PdfReader(work / f"{source}.pdf")
    box = body.pages[0].mediabox
    folios = headings(float(box.width), float(box.height), len(body.pages), status)
    writer = PdfWriter(clone_from=body)
    for page, layer in zip(writer.pages, folios.pages, strict=True):
        page.merge_page(layer)
        page.compress_content_streams()
    writer.add_metadata({"/Subject": subject, "/Creator": "Codex | XeLaTeX and ReportLab"})
    with target.open("wb") as stream:
        writer.write(stream)
    result = PdfReader(target)
    if len(result.pages) != len(body.pages) or len(result.outline) < 4:
        raise RuntimeError("Incomplete output or missing outline")
    print(f"{target.name}  {len(body.pages)} pages")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", choices=PAPERS)
    parser.add_argument("--work", type=Path, help="Keep TeX output files here")
    args = parser.parse_args()
    OUTPUT.mkdir(parents=True, exist_ok=True)
    for key in ([args.paper] if args.paper else PAPERS):
        if args.work:
            args.work.mkdir(parents=True, exist_ok=True)
            build(key, args.work.resolve())
        else:
            with TemporaryDirectory() as tmp:
                build(key, Path(tmp))
