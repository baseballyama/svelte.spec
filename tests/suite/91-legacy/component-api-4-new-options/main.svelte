<script>
	import { onMount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	let anchor;
	onMount(() => {
		const c = new Child({ target: container, anchor, props: { n: 1 }, context: new Map([['label', 'L']]) });
		console.log([...container.children].map((e) => e.outerHTML).join(''));
		c.$destroy();
		console.log([...container.children].map((e) => e.outerHTML).join(''));
	});
</script>

<div bind:this={container}><span>first</span><span bind:this={anchor}>last</span></div>
