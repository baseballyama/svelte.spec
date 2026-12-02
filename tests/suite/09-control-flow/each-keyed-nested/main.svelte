<script>
	let groups = $state([
		{ id: 1, items: [{ id: 'a' }, { id: 'b' }] },
		{ id: 2, items: [{ id: 'c' }] }
	]);
</script>

<button onclick={() => groups.reverse()}>reverse groups</button>
<button onclick={() => groups[1].items.reverse()}>reverse items</button>
<button onclick={() => groups[0].items.push({ id: 'd' })}>push</button>
<div>{#each groups as group (group.id)}<p>{group.id}:{#each group.items as item (item.id)}<span>{item.id}</span>{/each}</p>{/each}</div>
