<article data-n="e10" onclick={() => console.log('e10')}>
	<article data-n="e11" onclick={(e) => { console.log('e11'); e.stopPropagation(); }}>e11</article>
</article>
