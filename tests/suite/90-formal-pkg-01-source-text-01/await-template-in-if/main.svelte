<script>
	let x = 0, y;
	$: y = x;
</script>

{#if x}<b>{await x}</b>{/if}
