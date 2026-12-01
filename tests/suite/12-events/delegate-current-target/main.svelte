<div onclick={(e) => console.log('div', e.currentTarget.nodeName, e.target.nodeName)}>
	<button onclick={(e) => console.log('button', e.currentTarget.nodeName, e.target.nodeName)}><span>x</span></button>
</div>
