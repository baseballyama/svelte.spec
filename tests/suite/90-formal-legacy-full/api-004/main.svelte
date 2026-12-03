<script>
	import { onMount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = new Child({ target: container, props: { a: 4, b: 2 } });
		show();
		c.$set({ b: 3, b: 1 });
		show();
		c.b = 2;
		show();
		c.c = 7;
		show();
		c.$destroy();
		show();
		flushSync();
		show();
	});
</script>

<div bind:this={container}></div>
