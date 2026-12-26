<script>
	import { crossfade } from 'svelte/transition';
	import { flip } from 'svelte/animate';

	const linear = (t) => t;
	const at_once = () => ({ duration: 0, css: (t) => `opacity: ${t}` });
	const [send0, receive0] = crossfade({ duration: 128, easing: linear });
	const [send1, receive1] = crossfade({ duration: 64, easing: linear, fallback: at_once });
	/** The keys of the blocks after each flush. */
	const all = [
		[[0],[0],[]],
		[[0],[],[]],
		[[0],[2],[3,2]],
		[[],[3],[3]],
		[[0],[0,1,3],[2,3]]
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
	{#each lists[1] as k (k)}
		<p data-key={k} animate:flip={{ duration: 128, easing: linear }}></p>
	{/each}
</div>
<div id="b2">
	{#each lists[2] as k (k)}
		<p data-key={k} in:receive1={{ key: k }} out:send1={{ key: k }}></p>
	{/each}
</div>
