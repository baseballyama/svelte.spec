<script>
	import { on } from 'svelte/events';
	const nodes = [];
	$effect(() => {
		const offs = [];
		offs.push(on(nodes[0], 'click', () => console.log('on 0 0')));
		offs.push(on(nodes[0], 'click', () => console.log('on 0 1')));
		offs.push(on(nodes[1], 'click', () => console.log('on 1 0')));
		return () => offs.forEach((off) => off());
	});
</script>

<div data-i="2" bind:this={nodes[2]} onclick={(e) => { console.log('del 2'); e.stopPropagation(); }}><div data-i="1" bind:this={nodes[1]} onclick={(e) => { console.log('del 1'); e.stopPropagation(); }}><div data-i="0" bind:this={nodes[0]} onclick={() => console.log('del 0')}></div></div></div>
