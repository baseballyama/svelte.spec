<script>
	import Item from './Item.svelte';
	let items = [3, 2, 1];
</script>

{#each items as item}
	<Item {item} />
{/each}
<button on:click={() => (items = [1, 2, 3, 4, 5])}>x</button>
