<script>
	import { draw } from 'svelte/transition';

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
<svg id="b0">
	{#if lists[0].length}{@const k = 0}
		<path data-key={k} transition:draw={{ duration: 128, easing: linear }}></path>
	{/if}
</svg>
<svg id="b1">
	{#each lists[1] as k (k)}
		<path data-key={k} in:draw={{ duration: 128, easing: linear, delay: 64 }} out:draw={{ duration: 64, easing: linear }}></path>
	{/each}
</svg>
