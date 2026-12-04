<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 10; },
		() => { c = 0; },
		() => { c = 1; },
	];
	let step = 0;
</script>
<output><math><Child x={x} c={c} /></math></output><button onclick={() => steps[step++]()}>next</button>
