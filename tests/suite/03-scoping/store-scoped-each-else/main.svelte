<script>
	import { writable } from 'svelte/store';
	const items = writable([1, 2]);
</script>

{#each [] as items}
	<p>{items}</p>
{:else}
	<p>{$items}</p>
{/each}
