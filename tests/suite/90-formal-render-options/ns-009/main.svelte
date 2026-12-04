<svelte:options namespace="html" />
<script>
	import Child from './Child.svelte';
	let x = $state(3);
	let c = $state(1);
	const steps = [
		() => {},
		() => { c = 0; },
		() => {},
		() => { c = 1; },
	];
	let step = 0;
</script>
<output><div><Child x={x} c={c} /></div></output><button onclick={() => steps[step++]()}>next</button>
