<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;
</script>

{#each $a.l as item, i}
	{#if i === 1}
		<button on:click={() => { (item = 'new'); }}></button>
		<button on:click={() => { (item += 'er'); }}></button>
	{/if}
{/each}
{say(() => $a)}
