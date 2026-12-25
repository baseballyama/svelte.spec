<script>
	let x = 0, y;
	$: y = x;
</script>

<svelte:head><title>{await x}</title></svelte:head>
