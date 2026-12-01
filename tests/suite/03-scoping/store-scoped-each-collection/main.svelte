<script>
	import { writable } from 'svelte/store';
	const items = writable([1, 2]);
</script>

{#each $items as items}
	<p>{items}</p>
{/each}
