<script>
	let x = 0, y;
	$: y = x;
</script>

{#each [1] as i}<button on:click={async () => await i}>a</button>{/each}
