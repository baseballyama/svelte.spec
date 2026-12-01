<script>
	let items = ['a', 'b'];
</script>

{#each items as item}
	<input bind:value={item} />
{/each}
<p>{items.join(',')}</p>
