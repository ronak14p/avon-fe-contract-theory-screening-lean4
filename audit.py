"""Check project coverage, dependency closure, PDF hygiene and manifest scope."""
from pathlib import Path
from subprocess import check_output
import os
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
os.chdir(Path(__file__).resolve().parent)
names = []
for module, namespace in [('Agency', 'Agency'), ('Screening', 'Screen')]:
    source = Path(module+'.lean').read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b', source)
    names += [namespace+'.'+x for x in re.findall(r'^theorem (\w+)',source,re.M)]
assert len(names) == len(set(names)) == 36
paper = Path('main.tex').read_text()
for name in names:
    assert paper.count(r'\id{'+name.split('.')[1]+'}&') == 1, name
assert Path('axioms.txt').read_text().splitlines() == [
    f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
assert re.findall(r'^(\w+\.\w+) ', Path('statements.txt').read_text(),re.M) == names
print("PASS 36 declarations, assumption rows, signatures and kernel dependency reports")
meta = check_output(['pdfinfo','main.pdf']).decode()
assert re.search(r'^Pages:\s+12$', meta, re.M)
text = check_output(['pdftotext','-layout','main.pdf','-']).decode()
assert all(f'Theorem {n}' in text for n in range(1,8))
decoded = check_output(['qpdf','--qdf','--object-streams=disable','main.pdf','-'])
private = r'/home/|/mnt/|/Users/|[a-z]:\\|\bD-?0\d{3}|\bFE-?4\b|\bT3 Code\b|\bthread[_-]id\b'
for s in [paper,meta,text,decoded.decode('latin1'),decoded.decode('utf-16-be',errors='ignore')]:
    assert not re.search(private,s,re.I), 'Review manuscript identifiers'
    assert Path.home().name.casefold() not in s.casefold()
print("PASS 12 pages, seven theorem statements and manuscript privacy checks")
files = sorted(p.as_posix() for p in Path('.').rglob('*')
               if '.lake' not in p.parts and p.is_file() and p.name != 'SHA256SUMS.txt')
listed = sorted(row.split('  ',1)[1] for row in Path('SHA256SUMS.txt').read_text().splitlines())
assert listed == files, set(listed) ^ set(files)
print(f"PASS manifest coverage of all {len(files)} deliverable files")
