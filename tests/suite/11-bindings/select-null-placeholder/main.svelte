<script>
	const items = [{ id: 'a' }, { id: 'b' }];
	let foo = $state(null);
</script>

<select bind:value={foo} required>
	<option value={null} disabled>Select an option</option>
	{#each items as item}
		<option value={item}>{item.id}</option>
	{/each}
</select>
<button onclick={() => (foo = items[0])}>a</button>
<button onclick={() => (foo = null)}>reset</button>
<output>{foo === null ? 'null' : foo.id}</output>
