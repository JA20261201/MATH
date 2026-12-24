from fractions import Fraction as F
A=[[-3,1,1,0],[-1,-5,0,0],[0,0,0,1],[0,0,0,0]]
def mv(B,v): return [sum(a*b for a,b in zip(row,v)) for row in B]
def mm(B,C): return [mv(list(zip(*C)),row) for row in B]
def power(B,n):
    R=[[int(i==j) for j in range(len(B))] for i in range(len(B))]
    for _ in range(n): R=mm(R,B)
    return R
A1=[row[:2] for row in A[:2]]
A2=[row[2:] for row in A[2:]]
C1=[[A1[i][j]+4*int(i==j) for j in range(2)] for i in range(2)]
assert C1!=[[0,0],[0,0]] and power(C1,2)==[[0,0],[0,0]]
assert A2!=[[0,0],[0,0]] and power(A2,2)==[[0,0],[0,0]]
v=[F(-3,32),F(1,32),F(0),F(1)]
assert mv(power(A,4),v)==[0,0,0,0]
assert mv(power(A,4),mv(list(zip(*A)),mv(A,v)))==[-157,89,0,0]
assert sum(a*a for row in A1 for a in row)>=16*2
assert sum(a*a for row in A2 for a in row)==1
print('Exact defective −4 and non-Gram-invariant zero-primary witness: PASS')
