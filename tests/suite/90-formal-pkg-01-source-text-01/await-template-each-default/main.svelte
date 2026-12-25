<script>
	let x = 0, y;
	$: y = x;
</script>

{#each [{}] as { a = await x }}{a}{/each}
