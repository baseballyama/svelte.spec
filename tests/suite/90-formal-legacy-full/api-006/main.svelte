<script>
	import { onMount, flushSync, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 3, b: 4 } });
		show();
		c.$set({ c: 5 });
		show();
		c.$set({ a: 7, c: 6 });
		show();
		c.c = 3;
		show();
		c.b = 5;
		show();
		flushSync();
		show();
		flushSync();
		show();
	});
</script>

<div bind:this={container}></div>
