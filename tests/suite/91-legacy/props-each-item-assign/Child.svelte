<script>
	export let items;
</script>

{#each items as item}
	<button on:click={() => (item += 1)}>{item}</button>
{/each}
<p>{items.join(',')}</p>
