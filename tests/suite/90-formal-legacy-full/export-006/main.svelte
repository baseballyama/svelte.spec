<script>
	import { onMount, mount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = (c) => console.log(container.textContent, c.k, c.j, 'z' in c);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 1 } });
		show(c);
		c.$set({ z: 6 });
		show(c);
		c.$set({ a: 8, z: 7 });
		show(c);
		c.$set({ k: 3 });
		show(c);
		c.$set({ a: 6, k: 1 });
		show(c);
	});
</script>

<div bind:this={container}></div>
