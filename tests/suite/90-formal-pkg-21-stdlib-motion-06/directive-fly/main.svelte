<script>
	import { fly } from 'svelte/transition';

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
		<p data-key={k} transition:fly={{ duration: 128, easing: linear, x: 40, y: -8 }}></p>
	{/if}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} in:fly={{ duration: 128, easing: linear, delay: 32, y: '50%', opacity: 0.5 }} out:fly={{ duration: 64, easing: linear, x: 40, y: -8 }}></p>
	{/each}
</div>
