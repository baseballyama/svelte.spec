<script>
	const groups = [['a', 'b'], ['a', 'b']];
	let selected = $state([[], ['b']]);
</script>

{#each groups as group, i}
	{#each group as option}
		<input type="checkbox" bind:group={selected[i]} value={option} />
	{/each}
{/each}
<output>{JSON.stringify(selected)}</output>
