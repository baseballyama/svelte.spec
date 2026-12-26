<script>
	import { fade } from 'svelte/transition';
	import { flip } from 'svelte/animate';

	const linear = (t) => t;
	/** The keys of the blocks after each flush. */
	const all = [
		[[1,2,3],[1,2,3]],
		[[2,3],[4,2,3,1]],
		[[1,3,2],[2,3,1]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#each lists[0] as k (k)}
		<p data-key={k} transition:fade={{ duration: 128, easing: linear }} animate:flip={{ duration: 128, easing: linear }}></p>
	{/each}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} animate:flip={{ duration: 128, easing: linear }}></p>
	{/each}
</div>
