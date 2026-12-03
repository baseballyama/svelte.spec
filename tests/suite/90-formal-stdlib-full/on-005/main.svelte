<script>
	import { on } from 'svelte/events';
	const nodes = [];
	$effect(() => {
		const offs = [];
		offs.push(on(nodes[1], 'click', () => console.log('on 1 0')));
		offs.push(on(nodes[1], 'click', () => console.log('on 1 1')));
		offs.push(on(nodes[1].parentNode, 'click', () => console.log('on 2 0')));
		offs.push(on(nodes[1].parentNode, 'click', () => console.log('on 2 1')));
		return () => offs.forEach((off) => off());
	});
</script>

<div data-i="1" bind:this={nodes[1]} onclick={() => console.log('del 1')}><div data-i="0" bind:this={nodes[0]} onclick={() => console.log('del 0')}></div></div>
