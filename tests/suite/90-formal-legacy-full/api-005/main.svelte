<script>
	import { onMount, flushSync } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = createClassComponent({ component: Child, target: container, props: { a: 2, b: 1 } });
		show();
		c.b = 6;
		show();
		flushSync();
		show();
		c.b = 1;
		show();
		flushSync();
		show();
		c.a = 7;
		show();
		flushSync();
		show();
		c.$destroy();
		show();
		c.$set({ a: 7 });
		show();
	});
</script>

<div bind:this={container}></div>
