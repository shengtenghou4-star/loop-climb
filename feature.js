function topics(pool){
 if(!skills[0].attempts)return [3,...pool.filter(n=>n!==3)]
 return pool
}
function banner(){return `<div class="mast"><div><small>${"PYTHON   /   solve(xs)"}</small><h1>${lang==='cn'&&run()?.deck[run().idx]%6===3?"给你一个列表，能把它倒过来吗？":t('subtitle')}</h1></div>${button(t('library')+' ↗','special','dark')}</div>`}
function custom(v){return '<div class="cells" dir="ltr">'+v.sets[0].map((x,k)=>'<span>'+x+'<small>['+k+']</small></span>').join('')+'</div>'}
function widget(r){return !r?'':'<h3>solve(xs)</h3><div class="samples">'+q.sets.map((s,j)=>'<code dir="ltr">'+(j+1)+' · ['+s.join(', ')+']</code>').join('')+'</div>'}
function after(){return ''}
function activate(){let el=$('#code');if(el)el.onkeydown=e=>{if(e.key==='Tab'&&!e.shiftKey){e.preventDefault();el.setRangeText('    ',el.selectionStart,el.selectionEnd,'end')}}}
