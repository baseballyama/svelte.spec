<script>
	import Item from './Item.svelte';
	let n = $state(1);
</script>

{#each [0, 1] as i}
	<Item {i} {n} />
{/each}
<button onclick={() => n++}>inc</button>
