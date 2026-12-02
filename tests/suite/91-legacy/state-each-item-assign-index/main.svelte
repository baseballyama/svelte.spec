<script>
	let items = [1, 2, 3];
</script>

{#each items as item, i}
	<button on:click={() => item++}>{i}:{item}</button>
{/each}
<p>{items.join(',')}</p>
