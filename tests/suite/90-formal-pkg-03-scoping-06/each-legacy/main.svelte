<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;
</script>

{#each $a as item, i}
	{#if i === 1}
		<button on:click={() => { (item = 'new'); }}></button>
		<button on:click={() => { (item += 'er'); }}></button>
		<button on:click={() => { (item = objects[1]); (item.k = 2); }}></button>
	{/if}
{/each}
{say(() => $a)}
