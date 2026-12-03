<script>
	import { onMount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = new Child({ target: container, props: { a: 0, b: 2 } });
		show();
		c.a = 0;
		show();
		c.$set({ a: 7 });
		show();
		c.$set({ c: 8 });
		show();
		c.$set({ b: 6 });
		show();
		flushSync();
		show();
		flushSync();
		show();
	});
</script>

<div bind:this={container}></div>
