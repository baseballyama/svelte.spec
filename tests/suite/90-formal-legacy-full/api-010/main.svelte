<script>
	import { onMount, flushSync, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 4, b: 1 } });
		show();
		c.b = 6;
		show();
		c.a = 6;
		show();
		flushSync();
		show();
		unmount(c);
		show();
		c.$set({ a: 7 });
		show();
	});
</script>

<div bind:this={container}></div>
