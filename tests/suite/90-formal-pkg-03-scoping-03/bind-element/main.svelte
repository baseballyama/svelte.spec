<script>
	const a = $state(null);
</script>

{#if a}<svelte:element this="div" bind:this={a} />{/if}
