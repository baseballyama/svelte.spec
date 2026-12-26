<script>
	import { crossfade, fly, scale } from 'svelte/transition';

	const linear = (t) => t;
	const at_once = () => ({ duration: 0, css: (t) => `opacity: ${t}` });
	const [send0, receive0] = crossfade({ duration: 128, easing: linear, fallback: at_once });
	const [send1, receive1] = crossfade({ duration: 128, easing: linear, fallback: at_once });
	/** The keys of the blocks after each flush. */
	const all = [
		[[0],[3,0],[3,1,0,2]],
		[[],[2,0,1],[2]],
		[[0],[1,2,3],[]],
		[[0],[3],[2,1]],
		[[0],[3,1,2],[3,1]],
		[[0],[2,0],[3,1]]
	];
	let i = $state(0);
	const lists = $derived(all[i]);
</script>

<button onclick={() => i++}>next</button>
<div id="b0">
	{#if lists[0].length}{@const k = 0}
		<p data-key={k} in:scale={{ duration: 64, easing: linear, opacity: 0.25, key: k }} out:fly={{ duration: 128, easing: linear, x: 40, y: -8, key: k }}></p>
	{/if}
</div>
<div id="b1">
	{#each lists[1] as k (k)}
		<p data-key={k} in:receive0={{ key: k }} out:send0={{ key: k }}></p>
	{/each}
</div>
<div id="b2">
	{#each lists[2] as k (k)}
		<p data-key={k} in:receive1={{ key: k }} out:send1={{ key: k }}></p>
	{/each}
</div>
