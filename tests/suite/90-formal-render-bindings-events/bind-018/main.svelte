<script>
	let value = $state("x");
	const steps = [
		() => { value = 1; },
		() => { value = "y"; },
		() => { value = ""; },
	];
	let step = 0;
</script>

<input type="checkbox" bind:checked={value} />
<button onclick={() => steps[step++]()}>next</button>
<output>{JSON.stringify(value === undefined ? { undefined: true } : value)}</output>
