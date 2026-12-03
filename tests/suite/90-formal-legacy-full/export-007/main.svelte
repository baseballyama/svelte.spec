<script>
	import { onMount, mount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = (c) => console.log(container.textContent, c.k, c.j, 'z' in c);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 3 } });
		show(c);
		c.$set({ a: 2, z: 4 });
		show(c);
		c.$set({ k: 8, z: 6 });
		show(c);
		c.$set({ j: 5, k: 0 });
		show(c);
		c.$set({ a: 8, j: 0 });
		show(c);
		c.$set({ z: 5 });
		show(c);
	});
</script>

<div bind:this={container}></div>
