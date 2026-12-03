<script>
	import { onMount, mount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = (c) => console.log(container.textContent, c.k, c.j, 'z' in c);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 2 } });
		show(c);
		c.$set({ j: 1 });
		show(c);
		c.$set({ a: 2, z: 1 });
		show(c);
		c.$set({ k: 6, a: 1 });
		show(c);
		c.$set({ a: 6 });
		show(c);
		c.$set({ a: 6, j: 1 });
		show(c);
	});
</script>

<div bind:this={container}></div>
