<script>
	import Item from './Item.svelte';
	let ids = $state([1, 2, 3]);
</script>

<p><button onclick={() => (ids = ids.filter((id) => id !== 2))}>remove</button></p>
{#each ids as id (id)}<Item {id} />{/each}
