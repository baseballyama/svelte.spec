<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => { x = 1; },
		() => { x = 2; },
		() => { x = 1; },
		() => {},
	];
	let step = 0;
</script>
<output><Child x={x} c={c} /></output><button onclick={() => steps[step++]()}>next</button>
