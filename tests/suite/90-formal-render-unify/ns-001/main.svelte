<script>
	let x = $state(10);
	let c = $state(true);
	const steps = [
		() => {},
		() => { x = 3; c = false; },
		() => {},
		() => { x = 10; },
	];
	let step = 0;
</script>

<output><svg>{#if c}<title>{x}</title>{/if}</svg></output>
<button onclick={() => steps[step++]()}>next</button>
