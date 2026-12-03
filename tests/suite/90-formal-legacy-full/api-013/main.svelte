<script>
	import { onMount, flushSync } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = createClassComponent({ component: Child, target: container, props: { a: 2, b: 4 } });
		show();
		c.$set({ b: 4 });
		show();
		c.$set({ a: 0 });
		show();
		c.$set({ a: 6 });
		show();
		c.$set({ b: 1, a: 0 });
		show();
		c.c = 0;
		show();
		c.$set({ c: 0 });
		show();
		c.$destroy();
		show();
		c.$set({ a: 7 });
		show();
	});
</script>

<div bind:this={container}></div>
