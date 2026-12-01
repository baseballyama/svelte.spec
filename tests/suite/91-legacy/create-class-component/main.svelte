<script>
	import { onMount, flushSync } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	onMount(() => {
		const c = createClassComponent({ component: Child, target: container, props: { n: 1 } });
		console.log(container.textContent);
		c.$set({ n: 2 });
		console.log(container.textContent);
		flushSync();
		console.log(container.textContent);
		c.$destroy();
		console.log(JSON.stringify(container.textContent));
	});
</script>

<div bind:this={container}></div>
