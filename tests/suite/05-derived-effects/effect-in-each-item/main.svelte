<script>
	import Item from './Item.svelte';
	let items = $state([1, 2, 3]);
</script>

<button onclick={() => items.splice(1, 1)}>remove</button>
{#each items as item (item)}
	<Item {item} />
{/each}
