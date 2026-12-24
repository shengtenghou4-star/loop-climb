const PRODUCT='loop-climb';
const tracks=[PRODUCT];
const icons=['M14 12 5 22l9 10 M30 12l9 10-9 10 M26 6l-8 32'];
function glyph(i){return '<svg width="44" height="44" viewBox="0 0 44 44" aria-hidden="true"><path fill="none" stroke="currentColor" stroke-width="3.3" stroke-linejoin="round" stroke-linecap="round" d="'+icons[i]+'"/></svg>'}
const E=v=>String(v).replace(/[&<>"']/g,k=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[k]));
const pyBody=['sum(xs)','sum(1 for x in xs if x % 2 == 0)','len(set(xs))','xs[::-1]','max(xs)','sum(x for x in xs if x > 0)'];
function rng(v){return ()=>{v=(Math.imul(v,1664525)+1013904223)>>>0;return v/4294967296}}
function shuffle(a,r=Math.random){a=[...a];for(let i=a.length-1;i>0;i--){let j=Math.floor(r()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a}
const dims=[6,6,6,6,6,12,6,10,6,6];
function generate(i,seed){
 const v=seed%dims[i],r=rng(Math.imul(seed+13,317701)),n=(b=6)=>Math.floor(r()*b)+1;
 const num=(prompt,ans,eq,extra='')=>({kind:'number',prompt,ans,eq,extra});
 if(i===1||i===2){
  const sets=Array.from({length:3},(_,h)=>{
   const list=[n(7),-n(7),n(8),0,n(9),n(5)];list.push(list[h]);
   return list
  });
  return {kind:'py',prompt:t('py'+(v+1)),sets,v,starter:'def solve(xs):\n    return ',solution:'def solve(xs):\n    return '+pyBody[v]}
 }

}
function makeSet(i){const pool=shuffle(Array.from({length:dims[i]},(_,j)=>j));return topics(pool).slice(0,5).map(v=>Math.floor(Math.random()*1000000)*dims[i]+v)}
function asNumber(s){
 s=s.trim().normalize('NFKC').replace(/[٠-٩]/g,c=>c.charCodeAt(0)-1632).replace(/[٫,]/g,'.').replace('−','-').replace('٪','%')
 if(!/^[+-]?(?:\d+\.?\d*|\.\d+)(?:\/\d+\.?\d*|%)?$/.test(s))return NaN;
 if(s.endsWith('%'))return +s.slice(0,-1)/100
 const [a,b=1]=s.split('/');return a/b
}
