<script>
	let x = 0, y;
	$: y = x;
</script>

{#each await x as i}{i}{/each}
