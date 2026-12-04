<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(true);
	const steps = [
		() => { x = 10; },
		() => { x = 3; },
		() => {},
		() => { x = 1; c = false; },
	];
	let step = 0;
</script>
<output><svg><Child x={x} c={c} /></svg></output><button onclick={() => steps[step++]()}>next</button>
