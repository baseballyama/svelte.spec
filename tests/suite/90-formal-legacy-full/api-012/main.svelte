<script>
	import { onMount, flushSync, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 2, b: 4 } });
		show();
		c.$set({ b: 7 });
		show();
		c.a = 4;
		show();
		flushSync();
		show();
		c.$set({ a: 7 });
		show();
		c.$set({ a: 2, a: 6 });
		show();
	});
</script>

<div bind:this={container}></div>
