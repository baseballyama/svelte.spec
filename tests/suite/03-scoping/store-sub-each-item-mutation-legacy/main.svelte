<script>
	import { logged } from './store.js';
	const items = logged([{ n: 'a' }], 'items');
</script>

{#each $items as item}
	<button on:click={() => (item = { n: 'w' })}>w</button>
{/each}
<p>{$items[0].n}</p>
