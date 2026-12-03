<script>
	import { onMount, flushSync } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = createClassComponent({ component: Child, target: container, props: { a: 0, b: 0 } });
		show();
		flushSync();
		show();
		c.$set({ b: 8, b: 6 });
		show();
		c.c = 0;
		show();
		flushSync();
		show();
		c.$destroy();
		show();
		flushSync();
		show();
	});
</script>

<div bind:this={container}></div>
