<script>
	let items = $state([{ state: { sel: [] } }, { state: { sel: [] } }]);
</script>

{#each items as item}
	{@const s = item.state}
	<input type="checkbox" bind:group={s.sel} value="a" />
	<input type="checkbox" bind:group={s.sel} value="b" />
{/each}
<p>{JSON.stringify(items.map((item) => item.state.sel))}</p>
