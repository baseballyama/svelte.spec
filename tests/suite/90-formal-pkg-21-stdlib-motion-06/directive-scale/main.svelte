<script>
	import { scale } from 'svelte/transition';

	const linear = (t) => t;
	/** The keys of the blocks after each flush. */
	const all = [
		[[],[1]],
		[[0],[2,1]],
		[[],[2]],
		[[0],[2]],
		[[],[]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#if lists[0].length}{@const k = 0}
		<p data-key={k} transition:scale={{ duration: 128, easing: linear, start: 0.5 }}></p>
	{/if}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} in:scale={{ duration: 128, easing: linear, delay: 32, opacity: 0.25 }} out:scale={{ duration: 64, easing: linear, start: 0.5 }}></p>
	{/each}
</div>
