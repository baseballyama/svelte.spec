<script>
	import { onMount } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	let anchor;
	onMount(() => {
		const c = createClassComponent({ component: Child, target: container, anchor, props: { n: 1 }, context: new Map([['label', 'L']]) });
		console.log([...container.children].map((e) => e.outerHTML).join(''), c.n);
		c.n = 2;
		console.log([...container.children].map((e) => e.outerHTML).join(''), c.n);
		c.$destroy();
	});
</script>

<div bind:this={container}><span>first</span><span bind:this={anchor}>last</span></div>
