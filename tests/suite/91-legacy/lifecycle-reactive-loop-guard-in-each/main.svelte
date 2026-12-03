<script>
	import Item from './Item.svelte';
	const items = Array(20);
</script>

{#each items as item}
	<Item />
{/each}
