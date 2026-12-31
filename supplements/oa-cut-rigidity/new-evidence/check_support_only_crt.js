function tests(){
"use strict";
const ok=(c,m)=>{if(!c)throw Error(m)};
function powers(n){let L=[];for(let p=2;p<=n;p++){if(n%p)continue;let a=1;while(n%p===0){n/=p;a*=p}L.push(a)}return L}
const dist=(x,m)=>Math.min((x%m+m)%m,(m-(x%m+m)%m)%m);
function localRank(y,L){return Math.max(...L.map(l=>y.filter(v=>v%l!==0).length))}
function dp(d,Q,n,j,all){
 const L=powers(d*Q);let opts=[];
 if(!all){for(let M=0;M<2**L.length;M++){let m=L.reduce((a,l,i)=>(M>>i&1)?a*l:a,1);opts.push([L.map((_,i)=>M>>i&1),dist(d,m)**2])}}
 else{const M=d*Q;for(let x=0;x<M;x++)opts.push([L.map(l=>(d+x)%l===0?1:0),dist(x,M)**2])}
 let dp=new Map([[L.map(()=>0).join(","),0]]);
 for(let s=0;s<n;s++){let nx=new Map;for(const [key,v] of dp){let prev=key.split(",").map(Number);for(const [add,c] of opts){let k=prev.map((a,i)=>Math.min(j,a+add[i])).join(",");if(!nx.has(k)||nx.get(k)>v+c)nx.set(k,v+c)}}dp=nx}
 return dp.get(L.map(()=>j).join(","))
}
function crt(vals,L){let X=0n,m=1n;for(let i=0;i<L.length;i++){let a=BigInt(vals[i]),l=BigInt(L[i]),t=0n;while(t<l&&(X+m*t-a)%l!==0n)t++;ok(t<l,"crt");X+=m*t;m*=l}return X}
let words=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)words.push([a,b,(a+b)%3,(2*a+b)%3]);
function checkBuild(d,Q,rho){
 const L=powers(d*Q),y=rho.map(x=>d+x),r=localRank(y,L);let lists=L.map(l=>words.map((coord,i)=>[coord,y[i]]).filter(z=>z[1]%l!==0));
 const F=Array.from({length:r},(_,t)=>Array.from({length:4},(_,k)=>Array.from({length:3},(_,v)=>crt(lists.map(T=>t<T.length&&T[t][0][k]===v?k===0?T[t][1]:1:0),L))));
 for(let n=0;n<81;n++){let c=[Math.floor(n/27),Math.floor(n/9)%3,Math.floor(n/3)%3,n%3],i=words.findIndex(w=>w.every((a,k)=>a===c[k]));let X=F.reduce((v,T)=>v+T.reduce((q,ax,k)=>q*ax[c[k]],1n),0n);ok((X-BigInt(i<0?0:y[i]))%BigInt(d*Q)===0n,"native grid")}return r
}
let comparison=0;for(let d=2;d<=5;d++)for(let Q=2;Q<=8;Q++)for(let n=1;n<=5;n++)for(let j=1;j<=n;j++){ok(dp(d,Q,n,j,false)===dp(d,Q,n,j,true),"cover vs residual residue classes");comparison++}
let grids=0;for(let d=2;d<=6;d++)for(let Q=2;Q<=9;Q++)for(let h=0;h<8;h++){let rr=words.map((w,i)=>h===0?-d:(h*17+i*i*5+i*d+Q)%17-8);checkBuild(d,Q,rr);grids++}
let examples=[[2,4],[4,15],[3,2],[2,5],[2,2],[4,6]].map(([d,Q])=>[d,Q,dp(d,Q,9,3,false)]);
ok(examples.map(e=>e[2]).join(",")==="12,6,3,12,12,48","specific optima");
ok(localRank([2,4,0],[8])===2,"nonzero even residues survive: not just rank mod 2");
ok(localRank([3,5,0],[3,5])===1,"different surviving slots can be glued");
return {comparison,grids,examples,negativeControls:2};
}
console.log(tests());