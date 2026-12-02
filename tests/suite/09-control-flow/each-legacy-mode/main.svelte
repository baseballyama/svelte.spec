<script>
	let items = [{ id: 1, n: 'a' }, { id: 2, n: 'b' }];
	let next = 3;
</script>

<button on:click={() => (items = [{ id: next, n: String(next++) }, ...items])}>prepend</button>
<button on:click={() => (items = items.slice().reverse())}>reverse</button>
<button on:click={() => (items[0].n = 'X')}>mutate</button>
<button on:click={() => (items = [])}>clear</button>
<p>{#each items as item, i (item.id)}<span>{i}{item.n}</span>{:else}<i>none</i>{/each}</p>
<p>{#each items as { n }, i}<span>{i}{n}</span>{/each}</p>
