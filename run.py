"""Run in a single process and compare all recorded results."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
out = StringIO()
with redirect_stdout(out):
    run_path(str(here / 'checks.py'), run_name='__main__')
print(out.getvalue(), end='')
if out.getvalue() != (here / 'expected.txt').read_text(encoding='utf-8'):
    raise SystemExit('Output differs from expected.txt')
print('All checks passed.')
