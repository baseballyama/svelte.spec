<script>
	let selected = null;
	const items = ['a', 'b', 'c'];
</script>

{#each items as item}
	{#if item !== 'c'}
		<button on:click={() => (selected = item)}>{item}</button>
	{/if}
{/each}
<p>{selected}</p>
