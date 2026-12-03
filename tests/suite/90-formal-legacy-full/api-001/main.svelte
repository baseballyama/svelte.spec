<script>
	import { onMount, flushSync, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 3, b: 0 } });
		show();
		c.$set({ a: 8 });
		show();
		c.$set({ c: 6, b: 1 });
		show();
		c.$set({ b: 4, a: 5 });
		show();
		flushSync();
		show();
	});
</script>

<div bind:this={container}></div>
