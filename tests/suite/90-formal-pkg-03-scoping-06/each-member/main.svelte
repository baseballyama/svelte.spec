<script>
	import { say, stores, objects } from './data.js';
	const [a] = stores;
</script>

{#each $a as { n, o }, i}
	{#if i === 1}
		<button onclick={() => { (o.m = 5); }}></button>
		<button onclick={() => { o.m++; (o.m *= 3); }}></button>
		<input bind:value={o.m} />
	{/if}
{/each}
{say(() => $a)}
