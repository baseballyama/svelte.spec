<script>
	import { writable } from 'svelte/store';
	const items = writable([]);
	const list = $state([{ n: 1 }]);
</script>

{#each list ?? $items as item}
	<button
		onclick={() => {
			item.n = 2;
			console.log('after');
		}}>{item.n}</button>
{/each}
