<script>
	let x = 0, y;
	$: y = x;
</script>

{#if x}{@const a = await x}{a}{/if}
