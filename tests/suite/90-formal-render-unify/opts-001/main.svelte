<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => {},
		() => {},
		() => { x = 3; },
		() => { x = 2; },
	];
	let step = 0;
</script>

<output><Child x={x} c={c} /></output>
<button onclick={() => steps[step++]()}>next</button>
