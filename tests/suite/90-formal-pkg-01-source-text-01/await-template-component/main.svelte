<script>
	let x = 0, y;
	$: y = x;
</script>

<svelte:element this={await x} />
