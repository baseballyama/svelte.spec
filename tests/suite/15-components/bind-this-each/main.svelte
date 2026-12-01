<script>
	import Item from './Item.svelte';
	const ids = ['x', 'y', 'z'];
	let items = $state([]);
</script>

{#each ids as id, i}<Item {id} bind:this={items[i]} />{/each}
<span>{items.map((item) => item?.getId()).join(',')}</span>
