#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
export SOURCE_DATE_EPOCH=1797638400 LC_ALL=C.UTF-8
lean --version
lake build
lake env lean Audit.lean > axioms.txt
lake env lean Statements.lean > statements.txt
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex 2>.lake/tex-messages || {
    cat .lake/tex-messages >&2
    exit 1
}
if grep -E 'Overfull|Underfull|Warning|Missing character|undefined references' main.log ||
   grep -E '^(warning|error):' .lake/tex-messages; then
    echo 'Review TeX output' >&2
    exit 1
fi
mv main.log .lake/typesetting.log
qpdf --check main.pdf
python3 audit.py
sha256sum --check SHA256SUMS.txt
