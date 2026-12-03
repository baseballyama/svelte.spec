<script>
	import { onMount, mount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = (c) => console.log(container.textContent, c.k, c.j, 'z' in c);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 3 } });
		show(c);
		c.$set({ k: 6, z: 2 });
		show(c);
		c.$set({ j: 3 });
		show(c);
		c.$set({ z: 7, k: 7 });
		show(c);
		c.$set({ k: 6, a: 2 });
		show(c);
		c.$set({ a: 3 });
		show(c);
	});
</script>

<div bind:this={container}></div>
