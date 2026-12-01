<script>
	let items = $state([{ name: 'a' }, { name: 'b' }]);
	let keyed = $state([{ id: 1, name: 'x' }]);
</script>

<button onclick={() => (items[1].name = 'B')}>mutate</button>
<button onclick={() => (items[0] = { name: 'A' })}>replace</button>
<button onclick={() => (keyed[0].name = 'X')}>mutate keyed</button>
<p>{#each items as item}<span>{item.name}</span>{/each}</p>
<p>{#each keyed as item (item.id)}<span>{item.name}</span>{/each}</p>
