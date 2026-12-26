<script>
	import { crossfade, blur, fly } from 'svelte/transition';

	const linear = (t) => t;
	const fallback = (node, params, intro) => ({ duration: 96, css: (t) => `opacity: ${intro ? t * 0.5 : t}` });
	const [send0, receive0] = crossfade({ duration: 128, easing: linear, delay: 32 });
	const [send1, receive1] = crossfade({ duration: 64, easing: linear, delay: 32, fallback: fallback });
	/** The keys of the blocks after each flush. */
	const all = [
		[[],[0],[]],
		[[],[],[]],
		[[],[0],[2,1,3,0]],
		[[0],[0],[]],
		[[0],[0],[]],
		[[],[],[1,3,2,0]],
		[[0],[],[]],
		[[],[0],[3,0]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#if lists[0].length}{@const k = 0}
		<p data-key={k} in:receive0={{ key: k }} out:send0={{ key: k }}></p>
	{/if}
</div>
<div id="b1">
	{#if lists[1].length}{@const k = 0}
		<p data-key={k} transition:blur={{ duration: 64, easing: linear, delay: 32, amount: '2rem', opacity: 0.25, key: k }}></p>
	{/if}
</div>
<div id="b2">
	{#each lists[2] as k (k)}
		<p data-key={k} transition:fly={{ duration: 128, easing: linear, x: 40, y: -8, key: k }}></p>
	{/each}
</div>
