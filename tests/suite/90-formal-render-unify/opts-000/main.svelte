<script>
	import Child from './Child.svelte';
	let x = $state(3);
	let c = $state(false);
	const steps = [
		() => {},
		() => {},
		() => { c = true; },
		() => {},
	];
	let step = 0;
</script>

<output><svg><Child x={x} c={c} /></svg></output>
<button onclick={() => steps[step++]()}>next</button>
