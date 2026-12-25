<article data-n="e11" onclick={() => console.log('e11')}>
	<div data-n="e12" onclick={(e) => { console.log('e12'); e.stopPropagation(); }}>
		<div data-n="e13" onclick={() => console.log('e13')}>e13</div>
		<section data-n="e14" onclick={() => console.log('e14')}>e14</section>
	</div>
	<div data-n="e15">
		<div data-n="e16" onclick={() => console.log('e16')}>e16</div>
	</div>
</article>
