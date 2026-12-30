# Exact check of the constants of Section 4 of the note for 3 <= q < 60.
# It is not used in the Lean proof, which proves all of them for every q >= 3.
# Run: python -I checks/constants.py
from fractions import Fraction as Fr
from math import comb
for q in range(3,60):
    k=q*q+q; v=q*k; l=q+1; r=k+1; b=q*r; M=comb(v,2); F=Fr(v*q,2)
    A=(q-1)*comb(l,2); B=A-(q-1); D=lambda f:q*(q-1)+(k-2)*f
    assert B==Fr((q-1)*(k-2),2) and r*(k-1)-l*(v-1)==q and l*(k-2)-(v-2)==D(0) and v*r==k*b
    assert B==(q-2)*comb(q+1,2)+comb(q,2)+1
    L=2*(q-1)*(M*comb(l,2)+l*F)-Fr(q*(q-1)*v*comb(r,2),2)
    R=(L-B*M)/F; assert R==Fr(q-1,2)*(k+3*l-Fr(2,q))
    K=lambda f:2*(B+(q-1)*f*(f-1)+R*f)-l*D(f)
    for f in range(1,q+1): assert K(f)==f*(q*q-3+Fr(2,q)+2*(q-1)*(f-1))-2*(q-1)
    P=lambda f:K(f)+(q-f)*(f*(k-2)-2*q)-2*B
    assert P(2)==q*q*(q-2)+q-2+Fr(4,q) and P(q)==2*q**3-4*q*q+2
    assert P(3)-2*P(2)+P(1)==-2*q*(q-1)
    assert K(q)-4*B==q*(q-1)*(q-3) and K(1)-l*(q-3)==2+Fr(2,q) and K(2)>q*q
    assert 2*(A+k-2+B)==l*D(1) and l*(r-l)==v and b-l==v-1
print("ok")
