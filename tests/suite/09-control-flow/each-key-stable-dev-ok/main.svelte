<script>
	let items = $state([{ id: 1, g: 'a' }, { id: 2, g: 'b' }]);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<p>{#each items as item (item)}<span>{item.id}</span>{/each}</p>
<p>{#each items as item (item.g + '-' + item.id)}<span>{item.id}</span>{/each}</p>
<p>{#each items as { id }, i (id * 10 + i)}<span>{id}</span>{/each}</p>
