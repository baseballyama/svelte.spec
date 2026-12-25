<script>
	const p = Promise.resolve(1);
	
</script>

{#if p}{const x = $derived(await p)}<b>{x}</b>{/if}
