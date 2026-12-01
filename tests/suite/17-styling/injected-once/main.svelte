<script>
	import Item from './Item.svelte';
</script>

{#each [1, 2, 3] as n}<Item {n} />{/each}
