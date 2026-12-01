<script>
	let items = [{ n: 1 }];
	$: list = items;
	$: console.log('items', items[0].n);
</script>

{#each list as item}<button on:click={() => item.n++}>{item.n}</button>{/each}
