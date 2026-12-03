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
		const off0 = c.$on('x', (e) => { e.preventDefault(); });
		console.log(c.probe(event(true, false)));
		off0();
		console.log(c.probe(event(false, false)));
		console.log(c.probe(event(false, false)));
		const off1 = c.$on('x', (e) => { });
		console.log(c.probe(event(false, true)));
		console.log(c.probe(event(true, true)));
	});
</script>

<div bind:this={container}></div>
