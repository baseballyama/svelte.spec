<article data-n="e4" onclick={(e) => { console.log('e4'); e.stopImmediatePropagation(); }}>
	<div data-n="e5" onclick={(e) => { console.log('e5'); e.stopPropagation(); }}>
		<article data-n="e6" onclick={(e) => { console.log('e6'); e.stopPropagation(); }}>e6</article>
		<div data-n="e7">e7</div>
	</div>
	<section data-n="e8" onclick={() => console.log('e8')}>
		<section data-n="e9">e9</section>
		<div data-n="e10" onclick={(e) => { console.log('e10'); e.stopImmediatePropagation(); }}>e10</div>
	</section>
</article>
