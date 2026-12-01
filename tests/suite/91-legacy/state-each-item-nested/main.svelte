<script>
	let groups = [{ items: [{ n: 1 }] }];
	$: total = groups[0].items[0].n;
</script>

{#each groups as g}{#each g.items as item}<button on:click={() => item.n++}>{item.n}</button>{/each}{/each}
<p>{total}</p>
<button on:click={() => (groups = groups)}>r</button>
