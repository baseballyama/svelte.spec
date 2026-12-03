<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(1);
	const steps = [
		() => {},
		() => { c = false; },
		() => { x = 10; },
		() => { c = true; },
	];
	let step = 0;
</script>

<output><svg><Child x={x} c={c} /></svg></output>
<button onclick={() => steps[step++]()}>next</button>
