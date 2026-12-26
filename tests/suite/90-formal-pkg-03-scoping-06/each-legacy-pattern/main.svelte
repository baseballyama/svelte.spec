<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;
</script>

{#each $a as { n }, i}
	{#if i === 1}
		<button on:click={() => { (n = 3); }}></button>
		<button on:click={() => { (n -= 5); }}></button>
		<input bind:value={n} />
	{/if}
{/each}
{say(() => $a)}
