<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;
</script>

{#each $a.l as item, i}
	{#if i === 1}
		<button onclick={() => { (item.m = 5); }}></button>
		<button onclick={() => { item.m++; }}></button>
		<input bind:value={item.m} />
	{/if}
{/each}
{say(() => $a)}
