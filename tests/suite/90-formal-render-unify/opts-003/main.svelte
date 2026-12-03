<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => { c = 0; },
		() => {},
		() => { c = 1; },
		() => {},
	];
	let step = 0;
</script>

<output><svg><Child x={x} c={c} /></svg></output>
<button onclick={() => steps[step++]()}>next</button>
