<article data-n="e4" onclick={(e) => { console.log('e4'); e.stopImmediatePropagation(); }}>
	<div data-n="e5" onclick={() => console.log('e5')}>
		<article data-n="e6" onclick={() => console.log('e6')}>e6</article>
		<section data-n="e7" onclick={() => console.log('e7')}>e7</section>
	</div>
	<div data-n="e8" onclick={() => console.log('e8')}>
		<article data-n="e9" onclick={() => console.log('e9')}>e9</article>
		<div data-n="e10" onclick={() => console.log('e10')}>e10</div>
	</div>
</article>
