"""Deterministic, text-extractable output for the CW3 figure modules.

Single source of the two pins that decide what the PDF bytes are:

1. ``SOURCE_DATE_EPOCH``.  matplotlib writes the wall clock into the PDF
   ``/CreationDate`` unless the environment variable is set, so two runs of
   a generator used to produce different bytes and leave ``git status
   images/`` dirty.  Pinned to the timestamp of the figure round that
   produced ``images/`` (2026-11-09 19:31:03 -06:00), and forced rather
   than defaulted: a build or a release exports its own
   ``SOURCE_DATE_EPOCH``, which would otherwise be stamped into every
   figure and drift the committed bytes on each release.
2. ``pdf.fonttype = 42``.  Type 3 fonts on matplotlib 3.10 carry no
   ``/ToUnicode`` CMap, so ``pdftotext`` loses the math glyphs; CID
   TrueType embeds the CMap.

Why a module rather than a line in ``main.py``: the same pins must hold
whether a figure is produced through ``main.py`` or by running
``CW3_all_figures.py`` / ``CW3_gue_figures.py`` directly, and both of
those entry points import this file *before* matplotlib.  See
``docs/figures.md``.
"""

from __future__ import annotations

import os

os.environ["SOURCE_DATE_EPOCH"] = "1794274263"

# rcParams that decide the embedding.  Re-applied before every generator
# (the modules set their own ``RC`` dict, which does not carry these).
FONT_EMBEDDING = {
    "pdf.fonttype": 42,          # CID TrueType carries /ToUnicode
    "pdf.use14corefonts": False,
}

# The base size figures 4-8 were drawn with.  ``make_fig4`` used to set it
# on the global rcParams and never restore it, so figures 5-8 silently
# inherited it: generated on their own, they came out at 12 pt and differed
# from the committed PDFs.  Each of those figures now declares the size its
# artifact carries, so a figure no longer depends on what ran before it.
BIG_RC = {
    "font.size": 16,
    "axes.linewidth": 0.6,
}