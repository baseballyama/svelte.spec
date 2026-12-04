<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(1);
	let c = $state(1);
	const steps = [
		() => { x = 2; },
		() => { x = 3; c = 0; },
		() => { x = 1; c = 1; },
		() => { x = 2; c = false; },
	];
	let step = 0;
</script>
<output><svg><Child x={x} c={c} /></svg></output><button onclick={() => steps[step++]()}>next</button>
