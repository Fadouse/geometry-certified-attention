#!/bin/sh
# Reproducible build: see BUILD.md.
set -e
export TZ=UTC SOURCE_DATE_EPOCH=1796860800 FORCE_SOURCE_DATE=1
T=geometry_certified_attention
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error $T.tex >/dev/null
bibtex $T >/dev/null
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error $T.tex >/dev/null
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error $T.tex >/dev/null
