<script>
	function t(node) {
		console.log('called');
		return { css: () => 'opacity: 0' };
	}

	let items = [1, 2];
</script>

<p transition:t={console.log('params')}></p>
<div in:t|global></div>
<ul>
	{#each items as item (item)}
		<li animate:t={console.log('params')} out:t>{item}</li>
	{/each}
</ul>
