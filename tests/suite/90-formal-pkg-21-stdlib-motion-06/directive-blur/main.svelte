<script>
	import { blur } from 'svelte/transition';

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
		<p data-key={k} transition:blur={{ duration: 128, easing: linear, amount: 8 }}></p>
	{/if}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} in:blur={{ duration: 128, easing: linear, delay: 32, amount: '2rem', opacity: 0.25 }} out:blur={{ duration: 64, easing: linear, amount: 8 }}></p>
	{/each}
</div>
