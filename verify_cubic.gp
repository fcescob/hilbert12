\\ Run from the repository root: gp -fq verify_cubic.gp
\\ One period, not the infinite sum. All computations use exact integer,
\\ rational or quotient-ring arithmetic. isprime is PARI's proving test;
\\ even the factors used in order certificates are proved prime. No GRH,
\\ numerical root matching, class-field generator or class-group oracle.

check(ok, msg) = if(!ok, error(msg));
f(W,d,q) = W^3 - 3*q*W - 2*d*q;

\\ K = Q(s), s = sqrt(3) > 0. Put x = 2 h e/(d s + e), P(X,T) = XT/h.
\\ The two strict bounds below say 0 < x < 1 and x' < -1, so x generates K.
\\ E = K(zeta) = Q(zeta_12), quadratic over the real field K. In C take
\\ zeta_12 = exp(pi i/6), zeta = zeta_12^4. Write b,c = 1 + P(x,zeta^{1,2}).
\\ As |b-1| = |c-1| < 1/h, the logs based at 1 are single-valued. Set
\\ R1 = exp((log b + 2 log c)/3), R2 = exp((2 log b + log c)/3).
\\ Thus R1 R2 = bc exactly. The formal root below covers all three choices
\\ of R1, including this analytic choice; R2 is forced, not chosen anew.
period(d,e,h,q) = {
  my(k=5, t12=Mod('y,polcyclo(12,'y)), s=t12+1/t12, z=t12^4, ii=t12^3);
  my(x0=2*h*e/(d*s+e), u=d+e*s/3, b=1+x0*z/h, c=1+x0*z^2/h);
  \\ Both degrees are 1. The single coefficient has norm 1/h.
  check(8^k % h == 0 && h >= 100*k^3, "level grid");
  check(d>0 && e>0 && 3*d^2>e^2, "signs");
  check(((2*h-1)*e)^2 < 3*d^2 && 3*d^2 < ((2*h+1)*e)^2, "embeddings");
  check(s^2==3 && z^2+z+1==0 && z-z^2==ii*s, "cyclotomic identities");
  check(u*b==d+ii*e && u*c==d-ii*e, "scaling");

  \\ S1 = u R1, S2 = u R2, S1^3 = q(d-ie), S2^3 = q(d+ie), S1 S2 = q.
  \\ W = S1+S2 = u(3A-1) satisfies f(W)=0. The discriminant and
  \\ Eisenstein check below give a cyclic cubic L/K, still cubic over E.
  \\ Hence E(S1)=E(W) has degree 3 over E. Its generator S1 -> z S1
  \\ sends S2 -> z^2 S2 and restricts to sigma: A_j -> A_{j+1} on L.
  my(R1=Mod('x,'x^3-q*(d-ii*e))/u, R2=b*c/R1);
  my(A=vector(3,j,(1+z^(j-1)*R1+z^(2*(j-1))*R2)/3));
  my(W=vector(3,j,u*(3*A[j]-1)), Y=3*A[1]-1);
  check(R1^3==b*c^2 && R2^3==b^2*c && R1*R2==b*c, "compatible roots");
  for(j=1,3,check(f(W[j],d,q)==0,"cubic orbit"));
  check(matdet(matrix(3,3,j,l,A[1+(j+l-2)%3])) == -q/u^2, "normal basis over K");
  \\ Expanding f(uY)=0 solves for s; Y cannot be 2 or -1 by irreducibility.
  \\ Thus even Q(A) contains K, and equals L, not just a cubic subfield.
  check(-d*q*(Y-2)*(Y+1)^2/(e*((d^2+e^2/9)*Y^3-q*Y))==s, "recover K");
  \\ (S1-S2)(W^2-q) = -2ieq. This fixes the orientation of sigma over K.
  check(2*W[2]==-W[1]+2*e*q*s/(W[1]^2-q), "oriented conjugate");
}

\\ q = d^2+e^2 splits in K, by the exhibited r^2 = 3 mod q. At each
\\ prime above q the cubic is Eisenstein, hence totally, tamely ramified.
\\ disc(f) = 3 (6 e q)^2: irreducible over Q with nonsquare discriminant,
\\ square over K. Thus L=K(W) is the S3 splitting field over Q; Gal(L/K)
\\ is A3. This is genuinely nonabelian over Q, not merely nonnormal.
conductor(d,e,q,r) = {
  my(F=f('x,d,q));
  check(isprime(q) && q>3 && r^2==3 && gcd(q,2*d)==1, "split Eisenstein prime");
  check(poldisc(F)==3*(6*e*q)^2, "discriminant");
  \\ Only 2,3,e remain. A simple local root gives complete splitting over
  \\ K_v since L/K is cyclic of prime degree. Use 0 mod 2, 2d mod e and
  \\ Hensel on f(3V)/9 = 3V^3 - qV - 2(d/9)q (linear mod 3).
  check(f(0,d,q)%2==0 && (-3*q)%2!=0, "at 2");
  check(isprime(e) && f(2*d,d,q)%e==0 && (12*d^2-3*q)%e!=0, "at e");
  check(d%9==0 && q%3!=0, "at 3");
  \\ Each nontrivial character has tame conductor exponent one at both
  \\ primes dividing q, zero elsewhere. No infinite part (odd degree).
  \\ Hence conductor q O_K, relative discriminant (q O_K)^2.
}

hasOrder(a,n) = {
  my(fac=factor(n));
  check(prod(i=1,matsize(fac)[1],fac[i,1]^fac[i,2])==n, "factor product");
  check(a^n==1, "order bound");
  for(i=1,matsize(fac)[1],
    check(isprime(fac[i,1]) && a^(n/fac[i,1])!=1, "exact order"));
}

\\ O_K=Z[s] is norm-Euclidean (round both coefficients: |N|<=3/4).
\\ Unit norm -1 is impossible mod 3. The smallest unit >1 is 2+s:
\\ its two integral coefficients must be >=2, >=1 respectively. CRT and
\\ the ray exact sequence therefore give Cl_(q) = (F_q^* x F_q^*)/units.
\\ For a generator alpha=a+b*s let alpha_+,-=a +/- b*r and n=(q-1)/3.
\\ 2+r has order n even, so the unit image is exactly (v,v^-1) for v
\\ a cube. The map (N(alpha),chi(alpha)) with chi=(alpha_+/alpha_-)^n
\\ is onto F_q^* x mu_3: its kernel is precisely those units modulo q
\\ (if N=1 and alpha_+^(2n)=1 then alpha_+^n=1). This works for ideals
\\ since every ideal is principal and changing generators has no effect.
\\ By Artin reciprocity for L/K and equivariance under Gal(K/Q), the
\\ Artin quotient kills the first factor: conjugation fixes that factor
\\ but inverts Gal(L/K) inside S3. Hence the quotient is exactly chi,
\\ up to inversion. We fix its orientation by direct arithmetic Frobenius.
chi(a,b,r,n) = ((a+b*r)/(a-b*r))^n;

\\ For v=(a+b*s) of norm p here, compute entirely from reduction over F_p.
\\ Use the quadratic algebra B=F_p[Z]/(Z^2+Z+1) so no choice of prime of E
\\ or extraction of cube roots is needed, even if v is inert in E/K.
\\ Write delta = +/-1 congruent to p mod 3. In LE the Frobenius restricts
\\ to sigma^j on L, and fixes E or acts by complex conjugation according
\\ as delta=1 or -1. Conjugation swaps R1,R2. Thus for delta=1 we have
\\ R1^p/R1 = Z^j, and for delta=-1, R1^(p+1)/(bc) = Z^(-j) in reduction.
\\ Independently check W^p in F_p[W]/f against the oriented conjugates.
frobenius(a,b,d,e,h,q,r,omega) = {
  my(p=abs(a^2-3*b^2), s=-Mod(a,p)/b, u=d+e*s/3);
  check(isprime(p) && s^2==3 && u!=0 && gcd(p,6*e*q*h)==1, "good prime");
  my(z=Mod('y,Mod(1,p)*('y^2+'y+1)), delta=if(p%3==1,1,-1));
  my(x0=2*h*e/(d*s+e), B=1+x0*z/h, C=1+x0*z^2/h);
  my(v=(B*C^2)^((p-delta)/3)*(B*C)^((delta-1)/2));
  my(j=if(v==1,0,if(v==z^delta,1,2)));
  check(v==z^(delta*j), "period prediction");
  my(W=Mod('x,Mod(1,p)*f('x,d,q)), U=(-W+2*e*q*s/(W^2-q))/2);
  check(W^p==[W,U,-W-U][j+1], "arithmetic Frobenius");
  check(chi(a,b,r,(q-1)/3)==omega^j, "oriented Artin quotient");
  print("p=",p,", sqrt(3) -> ",lift(s),", E/K ",if(delta==1,"split","inert"),", j=",j);
  return(j);
}

verify() = {
  my(d=700002,e=37,h=2^14,q=d^2+e^2,n=(q-1)/3);
  my(r=Mod(29235612600,q),omega=(-1-r*d/e)/2);
  conductor(d,e,q,r);
  period(d,e,h,q);
  check(n%2==0 && omega^2+omega+1==0, "ray coordinates");
  hasOrder(2+r,n);
  print("S3 over Q; normal period basis over Q(sqrt(3)); conductor (",q,")");
  print("ray group C",q-1," x C3; Artin quotient chi = ",lift(omega),"^j mod ",q);
  \\ The two primes (1 +/- 2s) generate the FULL ray group: their norms
  \\ both give the primitive element -11, and their ratio generates mu_3.
  hasOrder(Mod(-11,q),q-1);
  my(j=frobenius(1,2,d,e,h,q,r,omega), l=frobenius(1,-2,d,e,h,q,r,omega));
  check(j!=0 && (j+l)%3==0, "ray generators");
  frobenius(4,1,d,e,h,q,r,omega);
  frobenius(1,-6,d,e,h,q,r,omega);
  print("OK");
}

iferr(verify(),err,print(err);quit(1));
quit(0);
