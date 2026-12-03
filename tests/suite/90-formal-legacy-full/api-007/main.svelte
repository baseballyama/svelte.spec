<script>
	import { onMount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = new Child({ target: container, props: { a: 3, b: 3 } });
		show();
		c.$set({ b: 4, a: 3 });
		show();
		c.$set({ c: 1 });
		show();
		c.$set({ a: 5, a: 3 });
		show();
		c.b = 5;
		show();
		flushSync();
		show();
		c.c = 2;
		show();
		c.$destroy();
		show();
		c.$set({ a: 7 });
		show();
	});
</script>

<div bind:this={container}></div>
