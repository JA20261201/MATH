let S=10n**18n; function log(N,D){let k=0n;while(N>=2n*D){D*=2n;k++}while(N<D){N*=2n;k--}function small(a,b){let u=a-b,v=a+b,L=0n;for(let j=0n;j<20n;j++){let n=2n*j+1n;L+=2n*S*u**n/(n*v**n)}return [L,L+21n]}let [l,h]=small(N,D),[l2,h2]=small(2n,1n);return [l+k*(k>=0n?l2:h2),h+k*(k>=0n?h2:l2)]}
let [l,h]=log(2n,1n), [c,d]=log(24n,1n), [a,b]=log(798n,35n), [e,f]=log(33n,25n);
function assert(p){if(!p)throw Error("comparison failed")}
function check(N,D,lo,hi){let [x,y]=log(N,D);assert(x>lo && y<hi)}
check(2n,1n,693147180550000000n,693147180570000000n);
check(24n,1n,3178053830340000000n,3178053830360000000n);
check(798n,35n,3126760535950000000n,3126760535970000000n);
check(33n,25n,277631736590000000n,277631736610000000n);
// F'(N/D)=7D/[12ln2(4D+N)]-2+(1+1/ln2)D/N.
function der(N,D,L,T){return [(7n*D*N*S+12n*(4n*D+N)*(D*(L+S)-2n*N*L))*T,12n*L*(4n*D+N)*N]}
function dc(N,D,lower,upper){let [nl,dl]=der(N,D,h,1000n),[nh,dh]=der(N,D,l,1000n);assert(nl>lower*dl && nh<upper*dh)}
dc(33n,25n,8n,9n);dc(133n,100n,-6n,-5n);
// F(33/25) upper <= (7*b-c)/(12*l) - 66/25 +(1+S/l)*f/S
assert(1000n*25n*((7n*b-c)*S+12n*(l+S)*f) < (288n*25n+66000n)*12n*l*S);
assert(2n*l*200n>29n*9n*S);
console.log("PASS all rational inequalities");
