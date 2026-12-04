<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(3);
	let c = $state(0);
	const steps = [
		() => { x = 1; c = true; },
		() => { x = 10; },
		() => { c = 1; },
		() => { x = 1; c = false; },
	];
	let step = 0;
</script>
<output><math><Child x={x} c={c} /></math></output><button onclick={() => steps[step++]()}>next</button>
