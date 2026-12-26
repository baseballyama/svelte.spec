<script>
	import { blur, draw, fade, fly, scale, slide } from 'svelte/transition';

	/** The keys of the blocks after each flush. */
	const all = [
		[[],[],[],[],[],[]],
		[[0],[0],[0],[0],[0],[0]],
		[[],[],[],[],[],[]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#if lists[0].length}{@const k = 0}
		<p data-key={k} transition:fade></p>
	{/if}
</div>
<div id="b1">
	{#if lists[1].length}{@const k = 0}
		<p data-key={k} transition:blur></p>
	{/if}
</div>
<div id="b2">
	{#if lists[2].length}{@const k = 0}
		<p data-key={k} transition:fly></p>
	{/if}
</div>
<div id="b3">
	{#if lists[3].length}{@const k = 0}
		<p data-key={k} transition:scale></p>
	{/if}
</div>
<div id="b4">
	{#if lists[4].length}{@const k = 0}
		<p data-key={k} transition:slide></p>
	{/if}
</div>
<svg id="b5">
	{#if lists[5].length}{@const k = 0}
		<path data-key={k} transition:draw></path>
	{/if}
</svg>
