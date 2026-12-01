<script>
	const items = [{ id: 1 }, { id: 2 }, { id: 1 }];
</script>

{#each items as item (item.id)}<span>{item.id}</span>{/each}
