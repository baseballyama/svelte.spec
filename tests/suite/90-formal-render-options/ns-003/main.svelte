<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(0);
	const steps = [
		() => {},
		() => { x = 1; c = false; },
		() => {},
		() => {},
	];
	let step = 0;
</script>
<output><div><Child x={x} c={c} /></div></output><button onclick={() => steps[step++]()}>next</button>
