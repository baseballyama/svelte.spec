<script>
	let x = 0, y;
	let list = [1];
	$: y = x;
</script>

{#each list as i}<p>{i}</p>{/each}
<button on:click={() => (x += 1)}>{y}</button>
