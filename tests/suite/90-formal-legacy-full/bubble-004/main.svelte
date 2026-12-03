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
		console.log(c.probe(event(false, false)));
		const off0 = c.$on('x', (e) => { e.preventDefault(); });
		off0();
		const off1 = c.$on('x', (e) => { });
		const off2 = c.$on('x', (e) => { e.preventDefault(); });
		const off3 = c.$on('x', (e) => { e.preventDefault(); });
		off2();
		console.log(c.probe(event(true, false)));
		console.log(c.probe(event(true, true)));
	});
</script>

<div bind:this={container}></div>
