<script>
	let x = $state(1);
	let c = $state(true);
	const steps = [
		() => { c = false; },
		() => {},
		() => { c = true; },
		() => {},
	];
	let step = 0;
</script>

<output><svg>{#if c}<title>{x}</title>{/if}</svg></output>
<button onclick={() => steps[step++]()}>next</button>
