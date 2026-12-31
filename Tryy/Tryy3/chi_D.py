#!/usr/bin/env python3
"""
chi_D.py  —  פונקציית החוקיות של המבנה

    χ_D(x) = 1   אם ורק אם   1 ≤ Q < W < E < R < T < Y ≤ 37   וגם   1 ≤ ABC ≤ 7
    χ_D(x) = 0   אחרת

אומרת אילו שורות *יכולות* להופיע (מותרות במבנה). לא אומרת איזו שורה *תופיע*.
מכל שורה מותרת נובעים אוטומטית כל האילוצים הנגזרים D1–D11.

שימוש:
  python3 chi_D.py 5 9 12 21 22 28 1            בדיקת שורה אחת  (Q W E R T Y ABC)
  python3 chi_D.py --file rows.csv              בדיקת קובץ עם עמודות Q,W,E,R,T,Y,ABC
  python3 chi_D.py --count                      ספירת כל השורות המותרות (מנייה מלאה)
אפשרויות:
  --strict      מוסיף את D5 כחוק מוחלט: ABC ≤ Y  (פוסל נקודה אחת: (1..6, 7))
  --observed    מוסיף את העובדות שנצפו ב־328 השורות (F1). אלה תצפיות, לא חוקי מבנה.
"""
import sys, csv, itertools

MAX_VAL, K, ABC_MAX = 37, 6, 7
# העובדות שנצפו בכל 328 השורות (רק עם --observed)
OBS_LO = (1, 2, 3, 6, 7, 11)
OBS_HI = (23, 28, 33, 35, 36, 37)

def chi_D(row, strict=False, observed=False):
    """row = (Q, W, E, R, T, Y, ABC).  מחזירה (True/False, רשימת הסיבות לפסילה)."""
    reasons = []
    if len(row) != K + 1:
        return False, [f'נדרשים 7 ערכים, התקבלו {len(row)}']
    a, c = tuple(row[:K]), row[K]
    # P1: תחום
    if not all(1 <= x <= MAX_VAL for x in a):
        reasons.append('P1: ערך מחוץ ל־1..37')
    # P2: סדר עולה ממש (גורר גם ערכים שונים)
    if not all(a[k] < a[k + 1] for k in range(K - 1)):
        reasons.append('P2: לא מתקיים Q<W<E<R<T<Y')
    # P3: תחום ABC
    if not (1 <= c <= ABC_MAX):
        reasons.append('P3: ABC מחוץ ל־1..7')
    if strict and not reasons and c > a[-1]:
        reasons.append('D5 (strict): ABC > Y')
    if observed and not reasons:
        for k, (lo, hi) in enumerate(zip(OBS_LO, OBS_HI)):
            if not lo <= a[k] <= hi:
                reasons.append(f'E: {"QWERTY"[k]} מחוץ לחלון שנצפה {lo}..{hi}')
        if not 41 <= sum(a) <= 182: reasons.append('E7: סכום מחוץ ל־41..182')
        if c in a[3:]: reasons.append('E2: ABC שווה ל־R, T או Y')
        if 1 + sum(v < c for v in a) > 4: reasons.append('E3: pos(ABC) > 4')
        run = best = 1
        for k in range(K - 1):
            run = run + 1 if a[k + 1] == a[k] + 1 else 1; best = max(best, run)
        if best > 4: reasons.append('E6: יותר מ־4 מספרים עוקבים')
    return (not reasons), reasons

def count_allowed(strict=False, observed=False):
    """מנייה מלאה של כל השורות המותרות."""
    n = 0
    for a in itertools.combinations(range(1, MAX_VAL + 1), K):
        for c in range(1, ABC_MAX + 1):
            n += chi_D(a + (c,), strict, observed)[0]
    return n

def main(argv):
    strict, observed = '--strict' in argv, '--observed' in argv
    args = [x for x in argv[1:] if x not in ('--strict', '--observed')]
    mode = f"מצב: חוקי מבנה{' + D5' if strict else ''}{' + עובדות שנצפו' if observed else ''}"
    if not args or args[0] in ('-h', '--help'):
        print(__doc__); return 0
    if args[0] == '--count':
        print(mode); n = count_allowed(strict, observed)
        print(f'שורות מותרות: {n:,}'); return 0
    if args[0] == '--file':
        rows = [[int(r[k]) for k in ('Q', 'W', 'E', 'R', 'T', 'Y', 'ABC')] for r in csv.DictReader(open(args[1]))]
        print(mode); ok = 0
        for i, r in enumerate(rows, 1):
            good, why = chi_D(r, strict, observed); ok += good
            if not good: print(f'שורה {i}: {r} -> 0 (אסורה)  {"; ".join(why)}')
        print(f'מותרות: {ok} מתוך {len(rows)}'); return 0
    row = [int(x) for x in args]
    good, why = chi_D(row, strict, observed)
    print(mode); print(f'{row} -> χ_D = {int(good)} ({"מותרת" if good else "אסורה"})')
    for w in why: print('  ', w)
    return 0

if __name__ == '__main__':
    sys.exit(main(sys.argv))
