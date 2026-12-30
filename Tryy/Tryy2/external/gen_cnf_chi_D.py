# CNF: "some selected record breaks a bound, an order or the Abc rule of its structure". argv: all | accepted (= without the records chi_D rejected)
import openpyxl,csv,warnings,sys
warnings.simplefilter('ignore'); T='../../'; mode=sys.argv[1]
raw=[[int(x) for x in (r[0],*r[2:9])] for r in openpyxl.load_workbook(T+'input/jspreadsheet.xlsx',read_only=True).active.iter_rows(min_row=2,values_only=True)]
seg={int(r['id']):r['segment'] for r in csv.DictReader(open(T+'input/stage2_colex_formal.csv'))}
LIM={r['structure']:[tuple(map(int,r[k].split('-'))) for k in ('Q','W','E','R','T','Y','Abc')] for r in csv.DictReader(open('../output/chi_D/bounds.tsv'),delimiter='\t')}
OUT=list(csv.DictReader(open('../output/chi_D/records.tsv'),delimiter='\t')); REJ={int(r['id']) for r in OUT if r['chi']=='0'}
if mode!='all': raw=[r for r in raw if r[0] not in REJ]
B=dict(S1=(39,39,None),S2=(36,8,1),S3=(39,39,None),S4=(40,40,None),S5=(42,42,None),S6=(45,45,None),S7=(49,49,None),S8=(45,45,None),S9=(34,10,4),S10=(37,8,3),S11=(37,7,3))
n=0; cl=[]
def new():
    global n; n+=1; return n
s=[new() for _ in raw]; g=[[new() for _ in range(61)] for _ in range(7)]; t={k:new() for k in B}   # g[k][v]: cell k >= v
for k in range(7):
    cl.append([g[k][0]]); cl+= [[-g[k][v+1],g[k][v]] for v in range(60)]
L=list(t); cl+=[[-t[a],-t[b]] for i,a in enumerate(L) for b in L[i+1:]]
cl.append(s[:])
for x,r in zip(s,raw):
    cl.append([-x,t[seg[r[0]]]])
    for k in range(7): cl+=[[-x,g[k][r[k+1]]],[-x,-g[k][r[k+1]+1]]]
V=[]
def viol(*u):
    v=new(); V.append(v); cl.extend([[-v,l] for l in u]); return v
for S,(N,K,j) in B.items():
    for k in range(7):
        lo,hi=LIM[S][k]
        viol(t[S],-g[k][lo]); viol(t[S],g[k][hi+1])
    if j is None:
        for q in range(6):
            v=viol(t[S]); cl+=[c for m in range(61) for c in ([-v,-g[6][m],g[q][m]],[-v,g[6][m],-g[q][m]])]
    else:
        v=viol(t[S]); cl+=[[-v,-g[j][m],g[6][m+1]] for m in range(60)]
for k in range(5):
    v=viol(); cl+=[[-v,-g[k+1][m],g[k][m]] for m in range(61)]
cl.append(V)
print('p cnf',n,len(cl)); print('\n'.join(' '.join(map(str,c))+' 0' for c in cl))
print(len(raw),'records; ids by variable: ',' '.join(str(r[0]) for r in raw),file=open(sys.argv[2],'w'))
