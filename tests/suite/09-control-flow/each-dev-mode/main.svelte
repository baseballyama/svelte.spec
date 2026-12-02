<script>
	let items = $state([{ id: 1, n: 'a' }, { id: 2, n: 'b' }, { id: 3, n: 'c' }]);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => items.pop()}>pop</button>
<button onclick={() => (items = [])}>clear</button>
<p>{#each items as item, i (item.id)}<span>{i}{item.n}</span>{:else}<i>none</i>{/each}</p>
<p>{#each items as item, i}<span>{i}{item.n}</span>{/each}</p>
