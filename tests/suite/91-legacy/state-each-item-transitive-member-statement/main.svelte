<script>
	let k = 0;
	let items = [{ n: 1 }];
	$: list = items;
	$: list.k = k;
	$: console.log(items[0].n);
</script>

{#each list as x}<button on:click={() => x.n++}>{x.n}</button>{/each}
