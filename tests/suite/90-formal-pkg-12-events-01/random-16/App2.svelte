<section data-n="e11" onclick={(e) => { console.log('e11'); e.stopImmediatePropagation(); }}>
	<article data-n="e12">
		<section data-n="e13" onclick={() => console.log('e13')}>e13</section>
		<div data-n="e14" onclick={() => console.log('e14')}>e14</div>
	</article>
</section>
