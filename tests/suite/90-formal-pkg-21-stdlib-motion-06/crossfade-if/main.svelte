<script>
	import { crossfade } from 'svelte/transition';

	const linear = (t) => t;
	const fallback = (node, params, intro) => ({ duration: 96, css: (t) => `opacity: ${intro ? t * 0.5 : t}` });
	const [send0, receive0] = crossfade({ fallback: fallback, duration: 64, easing: linear });
	/** The keys of the blocks after each flush. */
	const all = [
		[[0],[]],
		[[],[0]],
		[[0],[]],
		[[],[]],
		[[],[0]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#if lists[0].length}{@const k = 0}
		<p data-key={k} in:receive0={{ key: k, duration: 128 }} out:send0={{ key: k }}></p>
	{/if}
</div>
<div id="b1">
	{#if lists[1].length}{@const k = 0}
		<p data-key={k} in:receive0={{ key: k }} out:send0={{ key: k, delay: 32 }}></p>
	{/if}
</div>
