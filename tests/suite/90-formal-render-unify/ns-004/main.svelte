<script>
	let x = $state(10);
	let c = $state(false);
	const steps = [
		() => {},
		() => {},
		() => {},
		() => { x = 2; },
	];
	let step = 0;
</script>

<output><svg>{#if c}<title>{x}</title>{/if}</svg></output>
<button onclick={() => steps[step++]()}>next</button>
