<script>
	let x = 0, y;
	$: y = x;
</script>

{#if x}<svelte:self a={await x} />{/if}
