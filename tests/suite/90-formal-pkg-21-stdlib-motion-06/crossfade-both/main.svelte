<script>
	import { crossfade } from 'svelte/transition';

	const linear = (t) => t;
	const at_once = () => ({ duration: 0, css: (t) => `opacity: ${t}` });
	const [send0, receive0] = crossfade({ duration: 128, easing: linear, fallback: at_once });
	const [send1, receive1] = crossfade({ duration: 64, easing: linear });
	/** The keys of the blocks after each flush. */
	const all = [
		[[1,2,5],[3],[0],[]],
		[[3],[2,1],[],[0]],
		[[],[2,1],[0],[0]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#each lists[0] as k (k)}
		<p data-key={k} in:receive0={{ key: k }} out:send0={{ key: k }}></p>
	{/each}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} in:receive0={{ key: k }} out:send0={{ key: k }}></p>
	{/each}
</div>
<div id="b2">
	{#if lists[2].length}{@const k = 0}
		<p data-key={k} in:receive1={{ key: 9 }} out:send1={{ key: 9 }}></p>
	{/if}
</div>
<div id="b3">
	{#if lists[3].length}{@const k = 0}
		<p data-key={k} in:receive1={{ key: 9 }} out:send1={{ key: 9 }}></p>
	{/if}
</div>
