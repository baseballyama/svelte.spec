<script>
	import { flip } from 'svelte/animate';

	const linear = (t) => t;
	const double = (d) => d * 2;
	/** The keys of the blocks after each flush. */
	const all = [
		[[1,2,3],[1,2]],
		[[3,2,1],[1,2]],
		[[2,1,3],[2,1]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#each lists[0] as k (k)}
		<p data-key={k} animate:flip={{ duration: 128, easing: linear }}></p>
	{/each}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} animate:flip={{ duration: double, easing: linear, delay: 32 }}></p>
	{/each}
</div>
