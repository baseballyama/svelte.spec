<script>
	let d = $derived(1);
</script>

{#if d}{#key d}{#each [d] as x (x)}{x}{/each}{/key}{/if}
