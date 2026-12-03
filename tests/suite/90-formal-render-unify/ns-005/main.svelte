<script>
	import Child from './Child.svelte';
	let x = $state(1);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => { x = 10; },
		() => {},
	];
	let step = 0;
</script>

<output><svg><Child x={x} c={c} /></svg></output>
<button onclick={() => steps[step++]()}>next</button>
