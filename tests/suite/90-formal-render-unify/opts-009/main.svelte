<script>
	import Child from './Child.svelte';
	let x = $state(10);
	let c = $state(1);
	const steps = [
		() => { x = 2; c = true; },
		() => { x = 1; c = 1; },
		() => { c = true; },
		() => { x = 10; },
	];
	let step = 0;
</script>

<output><svg><Child x={x} c={c} /></svg></output>
<button onclick={() => steps[step++]()}>next</button>
