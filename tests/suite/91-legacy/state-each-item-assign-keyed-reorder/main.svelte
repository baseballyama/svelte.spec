<script>
	let items = [{ id: 1, n: 1 }, { id: 2, n: 2 }];
</script>

<button on:click={() => (items = [items[1], items[0]])}>r</button>
{#each items as x (x.id)}<button on:click={() => (x = { id: x.id, n: x.n * 10 })}>{x.n}</button>{/each}
<p>{items.map((i) => i.n).join(',')}</p>
