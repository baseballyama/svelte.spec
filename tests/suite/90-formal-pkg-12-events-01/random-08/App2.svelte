<article data-n="e9" onclick={() => console.log('e9')}>
	<section data-n="e10" onclick={(e) => { console.log('e10'); e.stopImmediatePropagation(); }}>
		<section data-n="e11" onclick={() => console.log('e11')}>e11</section>
		<section data-n="e12" onclick={() => console.log('e12')}>e12</section>
	</section>
	<section data-n="e13" onclick={() => console.log('e13')}>
		<div data-n="e14" onclick={() => console.log('e14')}>e14</div>
		<article data-n="e15" onclick={() => console.log('e15')}>e15</article>
	</section>
</article>
