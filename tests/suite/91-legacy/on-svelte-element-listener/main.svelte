<script>
	let tag = 'button';
	let count = 0;
</script>

<svelte:element this={tag} on:click={() => count++}>{count}</svelte:element>
<button on:click={() => (tag = tag === 'button' ? 'a' : 'button')}>swap</button>
