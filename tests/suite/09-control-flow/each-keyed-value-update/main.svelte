<script>
	let items = $state([{ id: 1, name: 'a' }, { id: 2, name: 'b' }]);
</script>

<button onclick={() => (items = [{ id: 2, name: 'B' }, { id: 1, name: 'A' }])}>replace</button>
<output>{#each items as item (item.id)}<span>{item.name}</span>{/each}</output>
