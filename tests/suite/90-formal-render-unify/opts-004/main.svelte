<script>
	import Child from './Child.svelte';
	let x = $state(3);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 10; },
		() => { x = 1; },
		() => {},
	];
	let step = 0;
</script>

<output><Child x={x} c={c} /></output>
<button onclick={() => steps[step++]()}>next</button>
