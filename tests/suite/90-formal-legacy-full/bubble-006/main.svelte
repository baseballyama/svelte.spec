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
		console.log(c.probe(event(true, false)));
		console.log(c.probe(event(true, true)));
		console.log(c.probe(event(false, true)));
		console.log(c.probe(event(false, true)));
		console.log(c.probe(event(true, true)));
		console.log(c.probe(event(true, false)));
		console.log(c.probe(event(false, true)));
		const off0 = c.$on('x', (e) => { });
		console.log(c.probe(event(true, true)));
	});
</script>

<div bind:this={container}></div>
