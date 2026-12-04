<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(0);
	const steps = [
		() => { c = 1; },
		() => {},
		() => {},
		() => { x = 3; c = 0; },
	];
	let step = 0;
</script>
<output><div><Child x={x} c={c} /></div></output><button onclick={() => steps[step++]()}>next</button>
