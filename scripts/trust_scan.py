"""Conservative Lean source screening, supplementary to kernel axiom audits."""
from pathlib import Path
import re


def code_only(text):
    """Remove Lean strings and line/nested block comments, preserving line numbers."""
    out = []
    i = depth = 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                out.extend('  ')
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                out.extend('  ')
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            out.extend('  ')
            i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            end = len(text) if end == -1 else end
            out.extend(' ' * (end - i))
            i = end
        elif text[i] == '"':
            out.append(' ')
            i += 1
            while i < len(text):
                if text[i] == '\\':
                    out.extend('  ')
                    i += 2
                elif text[i] == '"':
                    out.append(' ')
                    i += 1
                    break
                else:
                    out.append('\n' if text[i] == '\n' else ' ')
                    i += 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError('Unclosed block comment')
    return ''.join(out)


if __name__ == '__main__':
    forbidden = re.compile(r'\b(sorry|admit|sorryAx|axiom|constant|opaque|unsafe|'
                           r'native_decide|run_tac|implemented_by|skipKernelTC)\b')
    hits = []
    for source in [Path('EulerLean.lean'), *sorted(Path('EulerLean').rglob('*.lean'))]:
        code = code_only(source.read_text())
        if re.search(r'^\s*import\s+Scratch(?:\.|\s|$)', code, re.M):
            hits.append(f'{source}: forbidden production import from Scratch')
        for match in forbidden.finditer(code):
            line = code.count('\n', 0, match.start()) + 1
            hits.append(f'{source}:{line}: {match.group()}')
    if hits:
        raise SystemExit('\n'.join(hits))
    print('Production source screening passed (comments and strings excluded).')
