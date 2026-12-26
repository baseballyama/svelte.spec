<script>
	import { crossfade, blur } from 'svelte/transition';

	const linear = (t) => t;
	const at_once = () => ({ duration: 0, css: (t) => `opacity: ${t}` });
	const [send0, receive0] = crossfade({ duration: 128, easing: linear });
	const [send1, receive1] = crossfade({ duration: 64, easing: linear, delay: 32, fallback: at_once });
	/** The keys of the blocks after each flush. */
	const all = [
		[[],[],[1,0]],
		[[],[0],[2,0]],
		[[0],[0],[0,3,2]],
		[[],[],[2]],
		[[0],[0],[2,3,0]],
		[[],[],[1]],
		[[0],[],[]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#if lists[0].length}{@const k = 0}
		<p data-key={k} in:receive0={{ key: k, duration: 64 }} out:send0={{ key: k, duration: 64 }}></p>
	{/if}
</div>
<div id="b1">
	{#if lists[1].length}{@const k = 0}
		<p data-key={k}></p>
	{/if}
</div>
<div id="b2">
	{#each lists[2] as k (k)}
		<p data-key={k} transition:blur={{ duration: 128, easing: linear, delay: 32, amount: 8, key: k }}></p>
	{/each}
</div>
