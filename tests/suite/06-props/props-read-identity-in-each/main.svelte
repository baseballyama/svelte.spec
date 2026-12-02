<script>
	import Item from './Item.svelte';

	let items = $state([{ name: 'a' }, { name: 'b' }]);
</script>

{#each items as item (item)}
	<Item {item} {items} onclick={() => (item.name = item.name + '+')} />
{/each}

{#each items as item (item.name)}
	<Item {item} {items} onclick={() => (item.name = item.name + '+')} />
{/each}

{#each items as item}
	<Item {item} {items} onclick={() => (item.name = item.name + '+')} />
{/each}
