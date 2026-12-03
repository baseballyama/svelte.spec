<script>
	import { onMount, flushSync, mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = () => console.log(container.textContent);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 3, b: 3 } });
		show();
		flushSync();
		show();
		flushSync();
		show();
		c.a = 3;
		show();
		unmount(c);
		show();
		flushSync();
		show();
	});
</script>

<div bind:this={container}></div>
