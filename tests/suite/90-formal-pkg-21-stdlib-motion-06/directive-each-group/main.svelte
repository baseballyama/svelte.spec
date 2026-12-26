<script>
	import { fade, fly } from 'svelte/transition';

	const linear = (t) => t;
	/** The keys of the blocks after each flush. */
	const all = [
		[[1,2,3],[1,2]],
		[[4,2],[3,2]],
		[[4,3,2],[3]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#each lists[0] as k (k)}
		<p data-key={k} transition:fly={{ duration: 128, easing: linear, x: k }}></p>
	{/each}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} in:fade={{ duration: 128, easing: linear }}></p>
	{/each}
</div>
