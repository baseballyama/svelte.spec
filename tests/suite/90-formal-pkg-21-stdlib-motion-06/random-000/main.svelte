<script>
	import { crossfade } from 'svelte/transition';

	const linear = (t) => t;
	const at_once = () => ({ duration: 0, css: (t) => `opacity: ${t}` });
	const [send0, receive0] = crossfade({ duration: 64, easing: linear, fallback: at_once });
	const [send1, receive1] = crossfade({ duration: 128, easing: linear, delay: 32 });
	/** The keys of the blocks after each flush. */
	const all = [
		[[0],[0],[2,3]],
		[[],[0],[3,1,0,2]],
		[[],[0],[2,1,3]],
		[[],[],[2,1,3,0]],
		[[0],[],[3,2,0]]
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
		<p data-key={k} in:receive0={{ key: k }} out:send0={{ key: k }}></p>
	{/if}
</div>
<div id="b2">
	{#each lists[2] as k (k)}
		<p data-key={k}></p>
	{/each}
</div>
