<script>
	let tag = $state('div');
	let el = $state();
</script>

<svelte:element this={tag} bind:this={el} />
<button onclick={() => (tag = 'span')}>span</button>
<output>{el?.tagName}</output>
