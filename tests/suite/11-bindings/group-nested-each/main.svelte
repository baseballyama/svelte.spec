<script>
	let groups = $state([
		{ name: 'x', items: [{ sel: [] }] },
		{ name: 'y', items: [{ sel: [] }] }
	]);
</script>

{#each groups as group}
	{#each group.items as item}
		<input type="checkbox" bind:group={item.sel} value={group.name + '1'} />
		<input type="checkbox" bind:group={item.sel} value={group.name + '2'} />
	{/each}
{/each}
<output>{JSON.stringify(groups.map((g) => g.items.map((i) => i.sel)))}</output>
