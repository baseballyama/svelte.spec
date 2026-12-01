<script>
	let items = $state([{ name: 'a' }, { name: 'b' }]);
</script>

{#each items as item, i}
	<input bind:value={item.name} />
	<input bind:value={items[i].name} />
{/each}
<output>{items.map((item) => item.name).join(',')}</output>
