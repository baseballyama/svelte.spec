<script>
	let value = 'outer';
	let items = ['inner'];
</script>

<input bind:value />
{#each items as value}
	<input bind:value />
{/each}
<p>{value} {items.join()}</p>
