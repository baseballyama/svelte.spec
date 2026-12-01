<script>
	import { logged } from './store.js';
	const items = logged([{ n: 'a' }], 'items');
</script>

{#each $items as item}
	<input bind:value={item.n} />
	<button onclick={() => (item.n = 'z')}>z</button>
{/each}
<p>{$items[0].n}</p>
