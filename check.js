function judgeTask(req){
 const {q,code}=req;
 function python(xs) {
  const rt=makePy(),resp=JSON.parse(rt.handle(JSON.stringify({mode:'run',code:code+'\nprint(solve('+JSON.stringify(xs)+'))'})));
  if(resp.err||resp.status==='RE'||resp.status==='CE')throw Error((resp.err||resp.status).slice(0,180))
  const out=String(resp.out||'').trim().split('\n').pop()
  const wanted=[xs.reduce((a,b)=>a+b,0),xs.filter(x=>x%2===0).length,new Set(xs).size,[...xs].reverse(),Math.max(...xs),xs.reduce((a,b)=>b>0?a+b:a,0)][q.v]
  let value;try{value=JSON.parse(out)}catch{}
  return {ok:JSON.stringify(value)===JSON.stringify(wanted),out:out.slice(0,140)}
 }
 const results=q.sets.map(python)
 return {ok:results.every(x=>x.ok),hits:results.filter(x=>x.ok).length,out:results[0].out}
}
self.onmessage=e=>{try{postMessage(judgeTask(e.data))}catch(err){postMessage({ok:false,error:String(err.message||err).slice(0,200)})}}
