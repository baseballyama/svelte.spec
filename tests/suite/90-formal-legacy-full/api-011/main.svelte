<script>
	import { onMount, flushSync } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = createClassComponent({ component: Child, target: container, props: { a: 4, b: 2 } });
		show();
		c.c = 6;
		show();
		flushSync();
		show();
		c.$set({ c: 5 });
		show();
		flushSync();
		show();
		c.$set({ b: 2, c: 8 });
		show();
	});
</script>

<div bind:this={container}></div>
