<script>
	import Child from './Child.svelte';
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 3; },
		() => {},
		() => {},
	];
	let step = 0;
</script>
<output><Child x={x} c={c} /></output><button onclick={() => steps[step++]()}>next</button>
