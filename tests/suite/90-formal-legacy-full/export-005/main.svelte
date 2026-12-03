<script>
	import { onMount, mount } from 'svelte';
	import Child from './Child.svelte';
	let container;
	const show = (c) => console.log(container.textContent, c.k, c.j, 'z' in c);
	onMount(() => {
		const c = mount(Child, { target: container, props: { a: 4 } });
		show(c);
		c.$set({ k: 4 });
		show(c);
		c.$set({ j: 5 });
		show(c);
		c.$set({ z: 2 });
		show(c);
	});
</script>

<div bind:this={container}></div>
