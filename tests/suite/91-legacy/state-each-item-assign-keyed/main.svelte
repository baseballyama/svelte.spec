<script>
	let items = [{ id: 1, n: 'a' }, { id: 2, n: 'b' }];
</script>

{#each items as item (item.id)}
	<button on:click={() => (item = { ...item, n: item.n + '!' })}>{item.n}</button>
{/each}
<p>{items.map((i) => i.n).join(',')}</p>
