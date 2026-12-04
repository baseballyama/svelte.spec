<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(2);
	let c = $state(false);
	const steps = [
		() => { x = 3; c = 1; },
		() => { c = 0; },
		() => { x = 10; },
		() => {},
	];
	let step = 0;
</script>
<output><div><Child x={x} c={c} /></div></output><button onclick={() => steps[step++]()}>next</button>
