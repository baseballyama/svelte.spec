<script>
	let x = 0;
</script>

{#if x}<svelte:self a={await x} />{/if}
