<script>
	let items = $state([{ id: 1, name: 'a' }, { id: 2, name: 'b' }, { id: 3, name: 'c' }, { id: 4, name: 'd' }]);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => (items = [items[2], items[0], items[3], items[1]])}>shuffle</button>
<output>{#each items as item, i (item.id)}<span>{i}:{item.name}</span>{/each}</output>
