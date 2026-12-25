<script>
	let g;
	let items = [{ n: 1 }];
	$: list = items;
	$: console.log(items[0].n);
</script>

{#each list as g}<button on:click={() => g.n++}>{g.n}</button>{/each}
