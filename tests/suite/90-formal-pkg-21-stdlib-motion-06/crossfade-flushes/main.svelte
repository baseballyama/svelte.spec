<script>
	import { crossfade } from 'svelte/transition';

	const linear = (t) => t;
	const fallback = (node, params, intro) => ({ duration: 96, css: (t) => `opacity: ${intro ? t * 0.5 : t}` });
	const [send0, receive0] = crossfade({ duration: 128, easing: linear, fallback: fallback });
	const [send1, receive1] = crossfade({ duration: 128, easing: linear, fallback: fallback });
	/** The keys of the blocks after each flush. */
	const all = [
		[[1,2,3],[],[]],
		[[2,3],[],[]],
		[[2,3],[1],[]],
		[[3],[],[2]],
		[[],[4],[]]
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
	{#each lists[2] as k (k)}
		<p data-key={k} in:receive1={{ key: k }} out:send1={{ key: k }}></p>
	{/each}
</div>
