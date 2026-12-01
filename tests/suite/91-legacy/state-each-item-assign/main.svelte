<script>
	let items = ['a', 'b'];
</script>

{#each items as item}
	<button on:click={() => (item = item + '!')}>{item}</button>
{/each}
<p>{items.join(',')}</p>
