<script>
	import { onMount, flushSync, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 1, b: 1 } });
		show();
		flushSync();
		show();
		c.$set({ b: 0 });
		show();
		c.$set({ c: 5 });
		show();
		c.$set({ a: 1, c: 3 });
		show();
		c.$set({ b: 0, b: 2 });
		show();
		c.$set({ c: 0, c: 3 });
		show();
	});
</script>

<div bind:this={container}></div>
