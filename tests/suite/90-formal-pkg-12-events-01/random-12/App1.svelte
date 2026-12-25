<article data-n="e4" onclick={(e) => { console.log('e4'); e.stopPropagation(); }}>
	<article data-n="e5" onclick={() => console.log('e5')}>e5</article>
	<div data-n="e6" onclick={(e) => { console.log('e6'); e.stopImmediatePropagation(); }}>e6</div>
</article>
