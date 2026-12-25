<script>
	let x = 0, y;
	$: y = x;
</script>

{#each [1] as i}{$state.snapshot(i)}{/each}
