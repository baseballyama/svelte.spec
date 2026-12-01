<script>
	let count = $state(0);
	let tag = $derived(count >= 0 ? 'p' : 'span');
</script>

<svelte:element this={tag + ''} title={count}><input /></svelte:element>
<button onclick={() => count++}>inc</button>
