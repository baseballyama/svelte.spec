<script>
	import { onMount } from 'svelte';
	import { createClassComponent } from 'svelte/legacy';
	import Child from './Child.svelte';
	let container;
	const event = (cancelable, prevented) => {
		const e = new Event('x', { cancelable });
		if (prevented) e.preventDefault();
		return e;
	};
	onMount(() => {
		const c = createClassComponent({ component: Child, target: container, props: {} });
		const off0 = c.$on('x', (e) => { });
		off0();
		const off1 = c.$on('x', (e) => { e.preventDefault(); });
		off1();
		console.log(c.probe(event(true, false)));
		const off2 = c.$on('x', (e) => { });
		console.log(c.probe(event(true, false)));
		off2();
		console.log(c.probe(event(true, false)));
	});
</script>

<div bind:this={container}></div>
